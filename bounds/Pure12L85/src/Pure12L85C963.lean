import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200292 : CertTree := (.conflictDup 1 3 8 10)
theorem t200292_ok : checkTreeNode 12 85 14 [3,1,13,6,11,12,8,10,9,5,2] [] [] t200292 = true := by
  decide +kernel
def t200291 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200291_ok : checkTreeNode 12 85 14 [3,1,0,6,11,12,8,10,9,5,2] [13] [] t200291 = true := by
  decide +kernel
def t200290 : CertTree := (.conflictDup 1 3 8 10)
theorem t200290_ok : checkTreeNode 12 85 14 [3,1,13,6,11,8,10,12,9,5,2] [] [] t200290 = true := by
  decide +kernel
def t200289 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200289_ok : checkTreeNode 12 85 14 [3,1,0,6,11,8,10,12,9,5,2] [13] [] t200289 = true := by
  decide +kernel
def t200288 : CertTree := (.conflictDup 2 5 7 11)
theorem t200288_ok : checkTreeNode 12 85 14 [3,1,13,6,9,8,12,10,11,5,2] [] [] t200288 = true := by
  decide +kernel
def t200287 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200287_ok : checkTreeNode 12 85 14 [3,1,0,6,9,8,12,10,11,5,2] [13] [] t200287 = true := by
  decide +kernel
def t200286 : CertTree := (.conflictDup 0 3 8 11)
theorem t200286_ok : checkTreeNode 12 85 14 [3,1,13,6,8,11,9,12,10,5,2] [] [] t200286 = true := by
  decide +kernel
def t200285 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200285_ok : checkTreeNode 12 85 14 [3,1,0,6,8,11,9,12,10,5,2] [13] [] t200285 = true := by
  decide +kernel
def t183487 : CertTree := (.conflictDup 3 5 6 8)
theorem t183487_ok : checkTreeNode 12 85 13 [3,1,0,6,12,11,10,8,9,5,2] [] [] t183487 = true := by
  decide +kernel
def t183486 : CertTree := (.conflictDup 0 3 8 11)
theorem t183486_ok : checkTreeNode 12 85 13 [3,1,12,6,0,11,10,8,9,5,2] [] [] t183486 = true := by
  decide +kernel
def t183485 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183485_ok : checkTreeNode 12 85 13 [3,1,0,6,0,11,10,8,9,5,2] [12] [] t183485 = true := by
  decide +kernel
def t183484 : CertTree := (.conflictDup 4 6 7 10)
theorem t183484_ok : checkTreeNode 12 85 13 [3,1,0,6,12,10,11,8,9,5,2] [] [] t183484 = true := by
  decide +kernel
def t183483 : CertTree := (.conflictDup 0 3 8 11)
theorem t183483_ok : checkTreeNode 12 85 13 [3,1,12,6,0,10,11,8,9,5,2] [] [] t183483 = true := by
  decide +kernel
def t183482 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183482_ok : checkTreeNode 12 85 13 [3,1,0,6,0,10,11,8,9,5,2] [12] [] t183482 = true := by
  decide +kernel
def t183481 : CertTree := (.conflictDup 6 8 8 10)
theorem t183481_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,9,8,12,5,2] [] [] t183481 = true := by
  decide +kernel
def t183480 : CertTree := (.conflictDup 2 5 5 8)
theorem t183480_ok : checkTreeNode 12 85 13 [3,1,12,6,10,11,9,8,0,5,2] [] [] t183480 = true := by
  decide +kernel
def t183479 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183479_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,9,8,0,5,2] [12] [] t183479 = true := by
  decide +kernel
def t183478 : CertTree := (.conflictDup 3 5 7 9)
theorem t183478_ok : checkTreeNode 12 85 13 [3,1,0,6,12,9,11,8,10,5,2] [] [] t183478 = true := by
  decide +kernel
def t183477 : CertTree := (.conflictDup 2 4 7 9)
theorem t183477_ok : checkTreeNode 12 85 13 [3,1,12,6,0,9,11,8,10,5,2] [] [] t183477 = true := by
  decide +kernel
def t183476 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183476_ok : checkTreeNode 12 85 13 [3,1,0,6,0,9,11,8,10,5,2] [12] [] t183476 = true := by
  decide +kernel
def t183475 : CertTree := (.conflictDup 5 7 8 11)
theorem t183475_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,10,8,12,5,2] [] [] t183475 = true := by
  decide +kernel
def t183474 : CertTree := (.conflictDup 2 4 6 8)
theorem t183474_ok : checkTreeNode 12 85 13 [3,1,12,6,11,9,10,8,0,5,2] [] [] t183474 = true := by
  decide +kernel
def t183473 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183473_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,10,8,0,5,2] [12] [] t183473 = true := by
  decide +kernel
def t183472 : CertTree := (.conflictDup 4 6 7 9)
theorem t183472_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,10,8,12,5,2] [] [] t183472 = true := by
  decide +kernel
def t183471 : CertTree := (.conflictDup 2 4 6 8)
theorem t183471_ok : checkTreeNode 12 85 13 [3,1,12,6,9,11,10,8,0,5,2] [] [] t183471 = true := by
  decide +kernel
def t183470 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183470_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,10,8,0,5,2] [12] [] t183470 = true := by
  decide +kernel
def t183469 : CertTree := (.branch false t200291 [(2,t200292)])
theorem t183469_ok : checkTreeNode 12 85 13 [3,1,0,6,11,12,8,10,9,5,2] [] [] t183469 = true := by
  dsimp only [t183469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200291_ok,t200292_ok]
  decide +kernel
def t183468 : CertTree := (.conflictDup 0 3 8 11)
theorem t183468_ok : checkTreeNode 12 85 13 [3,1,12,6,11,0,8,10,9,5,2] [] [] t183468 = true := by
  decide +kernel
def t183467 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183467_ok : checkTreeNode 12 85 13 [3,1,0,6,11,0,8,10,9,5,2] [12] [] t183467 = true := by
  decide +kernel
def t183466 : CertTree := (.conflictDup 3 6 6 9)
theorem t183466_ok : checkTreeNode 12 85 13 [3,1,0,6,12,10,8,11,9,5,2] [] [] t183466 = true := by
  decide +kernel
def t183465 : CertTree := (.conflictDup 0 3 8 11)
theorem t183465_ok : checkTreeNode 12 85 13 [3,1,12,6,0,10,8,11,9,5,2] [] [] t183465 = true := by
  decide +kernel
def t183464 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183464_ok : checkTreeNode 12 85 13 [3,1,0,6,0,10,8,11,9,5,2] [12] [] t183464 = true := by
  decide +kernel
def t183463 : CertTree := (.conflictDup 4 6 7 9)
theorem t183463_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,8,12,9,5,2] [] [] t183463 = true := by
  decide +kernel
def t183462 : CertTree := (.conflictDup 0 3 8 11)
theorem t183462_ok : checkTreeNode 12 85 13 [3,1,12,6,11,10,8,0,9,5,2] [] [] t183462 = true := by
  decide +kernel
def t183461 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183461_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,8,0,9,5,2] [12] [] t183461 = true := by
  decide +kernel
def t183460 : CertTree := (.conflictDup 5 7 8 11)
theorem t183460_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,8,9,12,5,2] [] [] t183460 = true := by
  decide +kernel
def t183459 : CertTree := (.conflictDup 2 5 5 8)
theorem t183459_ok : checkTreeNode 12 85 13 [3,1,12,6,10,11,8,9,0,5,2] [] [] t183459 = true := by
  decide +kernel
def t183458 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183458_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,8,9,0,5,2] [12] [] t183458 = true := by
  decide +kernel
def t183457 : CertTree := (.conflictDup 5 7 8 11)
theorem t183457_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,8,10,12,5,2] [] [] t183457 = true := by
  decide +kernel
def t183456 : CertTree := (.conflictDup 2 4 6 8)
theorem t183456_ok : checkTreeNode 12 85 13 [3,1,12,6,9,11,8,10,0,5,2] [] [] t183456 = true := by
  decide +kernel
def t183455 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183455_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,8,10,0,5,2] [12] [] t183455 = true := by
  decide +kernel
def t183454 : CertTree := (.conflictDup 4 6 7 9)
theorem t183454_ok : checkTreeNode 12 85 13 [3,1,0,6,12,8,10,11,9,5,2] [] [] t183454 = true := by
  decide +kernel
def t183453 : CertTree := (.conflictDup 0 3 8 11)
theorem t183453_ok : checkTreeNode 12 85 13 [3,1,12,6,0,8,10,11,9,5,2] [] [] t183453 = true := by
  decide +kernel
def t183452 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183452_ok : checkTreeNode 12 85 13 [3,1,0,6,0,8,10,11,9,5,2] [12] [] t183452 = true := by
  decide +kernel
def t183451 : CertTree := (.branch false t200289 [(2,t200290)])
theorem t183451_ok : checkTreeNode 12 85 13 [3,1,0,6,11,8,10,12,9,5,2] [] [] t183451 = true := by
  dsimp only [t183451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200289_ok,t200290_ok]
  decide +kernel
def t183450 : CertTree := (.conflictDup 0 3 8 11)
theorem t183450_ok : checkTreeNode 12 85 13 [3,1,12,6,11,8,10,0,9,5,2] [] [] t183450 = true := by
  decide +kernel
def t183449 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183449_ok : checkTreeNode 12 85 13 [3,1,0,6,11,8,10,0,9,5,2] [12] [] t183449 = true := by
  decide +kernel
def t183448 : CertTree := (.conflictDup 5 7 8 11)
theorem t183448_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,11,9,12,5,2] [] [] t183448 = true := by
  decide +kernel
def t183447 : CertTree := (.conflictDup 2 5 5 8)
theorem t183447_ok : checkTreeNode 12 85 13 [3,1,12,6,10,8,11,9,0,5,2] [] [] t183447 = true := by
  decide +kernel
def t183446 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183446_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,11,9,0,5,2] [12] [] t183446 = true := by
  decide +kernel
def t183445 : CertTree := (.conflictDup 3 5 8 11)
theorem t183445_ok : checkTreeNode 12 85 13 [3,1,0,6,12,8,9,10,11,5,2] [] [] t183445 = true := by
  decide +kernel
def t183444 : CertTree := (.conflictDup 2 4 8 11)
theorem t183444_ok : checkTreeNode 12 85 13 [3,1,12,6,0,8,9,10,11,5,2] [] [] t183444 = true := by
  decide +kernel
def t183443 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183443_ok : checkTreeNode 12 85 13 [3,1,0,6,0,8,9,10,11,5,2] [12] [] t183443 = true := by
  decide +kernel
def t183442 : CertTree := (.conflictDup 5 7 8 10)
theorem t183442_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,9,11,12,5,2] [] [] t183442 = true := by
  decide +kernel
def t183441 : CertTree := (.conflictDup 2 5 5 8)
theorem t183441_ok : checkTreeNode 12 85 13 [3,1,12,6,10,8,9,11,0,5,2] [] [] t183441 = true := by
  decide +kernel
def t183440 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183440_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,9,11,0,5,2] [12] [] t183440 = true := by
  decide +kernel
def t183439 : CertTree := (.branch false t200287 [(2,t200288)])
theorem t183439_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,12,10,11,5,2] [] [] t183439 = true := by
  dsimp only [t183439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200287_ok,t200288_ok]
  decide +kernel
def t183438 : CertTree := (.conflictDup 2 4 8 11)
theorem t183438_ok : checkTreeNode 12 85 13 [3,1,12,6,9,8,0,10,11,5,2] [] [] t183438 = true := by
  decide +kernel
def t183437 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183437_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,0,10,11,5,2] [12] [] t183437 = true := by
  decide +kernel
def t183436 : CertTree := (.conflictDup 5 7 8 11)
theorem t183436_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,11,10,12,5,2] [] [] t183436 = true := by
  decide +kernel
def t183435 : CertTree := (.conflictDup 1 4 5 7)
theorem t183435_ok : checkTreeNode 12 85 13 [3,1,12,6,9,8,11,10,0,5,2] [] [] t183435 = true := by
  decide +kernel
def t183434 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183434_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,11,10,0,5,2] [12] [] t183434 = true := by
  decide +kernel
def t183433 : CertTree := (.conflictDup 4 6 8 10)
theorem t183433_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,10,11,12,5,2] [] [] t183433 = true := by
  decide +kernel
def t183432 : CertTree := (.conflictDup 2 4 5 7)
theorem t183432_ok : checkTreeNode 12 85 13 [3,1,12,6,9,8,10,11,0,5,2] [] [] t183432 = true := by
  decide +kernel
def t183431 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183431_ok : checkTreeNode 12 85 13 [3,1,0,6,9,8,10,11,0,5,2] [12] [] t183431 = true := by
  decide +kernel
def t183430 : CertTree := (.conflictDup 3 6 7 11)
theorem t183430_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,11,9,10,5,2] [] [] t183430 = true := by
  decide +kernel
def t183429 : CertTree := (.conflictDup 2 5 7 11)
theorem t183429_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,11,9,10,5,2] [] [] t183429 = true := by
  decide +kernel
def t183428 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183428_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,11,9,10,5,2] [12] [] t183428 = true := by
  decide +kernel
def t183427 : CertTree := (.conflictDup 4 6 7 9)
theorem t183427_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,10,9,11,5,2] [] [] t183427 = true := by
  decide +kernel
def t183426 : CertTree := (.conflictDup 2 4 8 11)
theorem t183426_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,10,9,11,5,2] [] [] t183426 = true := by
  decide +kernel
def t183425 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183425_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,10,9,11,5,2] [12] [] t183425 = true := by
  decide +kernel
def t183424 : CertTree := (.conflictDup 5 7 7 9)
theorem t183424_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,11,9,12,5,2] [] [] t183424 = true := by
  decide +kernel
def t183423 : CertTree := (.conflictDup 0 5 5 8)
theorem t183423_ok : checkTreeNode 12 85 13 [3,1,12,6,8,10,11,9,0,5,2] [] [] t183423 = true := by
  decide +kernel
def t183422 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183422_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,11,9,0,5,2] [12] [] t183422 = true := by
  decide +kernel
def t183421 : CertTree := (.conflictDup 3 6 7 10)
theorem t183421_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,9,11,10,5,2] [] [] t183421 = true := by
  decide +kernel
def t183420 : CertTree := (.conflictDup 2 5 7 10)
theorem t183420_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,9,11,10,5,2] [] [] t183420 = true := by
  decide +kernel
def t183419 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183419_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,9,11,10,5,2] [12] [] t183419 = true := by
  decide +kernel
def t183418 : CertTree := (.branch false t200285 [(2,t200286)])
theorem t183418_ok : checkTreeNode 12 85 13 [3,1,0,6,8,11,9,12,10,5,2] [] [] t183418 = true := by
  dsimp only [t183418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200285_ok,t200286_ok]
  decide +kernel
def t183417 : CertTree := (.conflictDup 1 4 4 6)
theorem t183417_ok : checkTreeNode 12 85 13 [3,1,12,6,8,11,9,0,10,5,2] [] [] t183417 = true := by
  decide +kernel
def t183416 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183416_ok : checkTreeNode 12 85 13 [3,1,0,6,8,11,9,0,10,5,2] [12] [] t183416 = true := by
  decide +kernel
def t183415 : CertTree := (.conflictDup 3 6 7 10)
theorem t183415_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,9,10,11,5,2] [] [] t183415 = true := by
  decide +kernel
def t183414 : CertTree := (.conflictDup 2 4 8 11)
theorem t183414_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,9,10,11,5,2] [] [] t183414 = true := by
  decide +kernel
def t183413 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183413_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,9,10,11,5,2] [12] [] t183413 = true := by
  decide +kernel
def t183412 : CertTree := (.conflictDup 5 7 8 11)
theorem t183412_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,9,11,12,5,2] [] [] t183412 = true := by
  decide +kernel
def t183411 : CertTree := (.conflictDup 0 5 5 8)
theorem t183411_ok : checkTreeNode 12 85 13 [3,1,12,6,8,10,9,11,0,5,2] [] [] t183411 = true := by
  decide +kernel
def t183410 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183410_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,9,11,0,5,2] [12] [] t183410 = true := by
  decide +kernel
def t183409 : CertTree := (.conflictDup 5 7 7 9)
theorem t183409_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,12,10,11,5,2] [] [] t183409 = true := by
  decide +kernel
def t183408 : CertTree := (.conflictDup 2 4 8 11)
theorem t183408_ok : checkTreeNode 12 85 13 [3,1,12,6,8,9,0,10,11,5,2] [] [] t183408 = true := by
  decide +kernel
def t183407 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183407_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,0,10,11,5,2] [12] [] t183407 = true := by
  decide +kernel
def t183406 : CertTree := (.conflictDup 4 6 8 10)
theorem t183406_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,11,10,12,5,2] [] [] t183406 = true := by
  decide +kernel
def t183405 : CertTree := (.conflictDup 0 5 5 8)
theorem t183405_ok : checkTreeNode 12 85 13 [3,1,12,6,8,9,11,10,0,5,2] [] [] t183405 = true := by
  decide +kernel
def t183404 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183404_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,11,10,0,5,2] [12] [] t183404 = true := by
  decide +kernel
def t183403 : CertTree := (.conflictDup 3 6 7 9)
theorem t183403_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,10,12,11,5,2] [] [] t183403 = true := by
  decide +kernel
def t183402 : CertTree := (.conflictDup 2 4 8 11)
theorem t183402_ok : checkTreeNode 12 85 13 [3,1,12,6,8,9,10,0,11,5,2] [] [] t183402 = true := by
  decide +kernel
def t183401 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183401_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,10,0,11,5,2] [12] [] t183401 = true := by
  decide +kernel
def t183400 : CertTree := (.conflictDup 5 7 8 11)
theorem t183400_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,10,11,12,5,2] [] [] t183400 = true := by
  decide +kernel
def t183399 : CertTree := (.conflictDup 0 5 5 8)
theorem t183399_ok : checkTreeNode 12 85 13 [3,1,12,6,8,9,10,11,0,5,2] [] [] t183399 = true := by
  decide +kernel
def t183398 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183398_ok : checkTreeNode 12 85 13 [3,1,0,6,8,9,10,11,0,5,2] [12] [] t183398 = true := by
  decide +kernel
def t153587 : CertTree := (.branch false t183485 [(2,t183486),(4,t183487)])
theorem t153587_ok : checkTreeNode 12 85 12 [3,1,0,6,0,11,10,8,9,5,2] [] [] t153587 = true := by
  dsimp only [t153587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183485_ok,t183486_ok,t183487_ok]
  decide +kernel
def t153586 : CertTree := (.conflictDup 3 5 7 9)
theorem t153586_ok : checkTreeNode 12 85 12 [3,1,0,6,11,0,10,8,9,5,2] [] [] t153586 = true := by
  decide +kernel
def t153585 : CertTree := (.conflictDup 2 4 7 9)
theorem t153585_ok : checkTreeNode 12 85 12 [3,1,11,6,0,0,10,8,9,5,2] [] [] t153585 = true := by
  decide +kernel
def t153584 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t153584_ok : checkTreeNode 12 85 12 [3,1,0,6,0,0,10,8,9,5,2] [11] [] t153584 = true := by
  decide +kernel
def t153583 : CertTree := (.branch false t183482 [(2,t183483),(4,t183484)])
theorem t153583_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,11,8,9,5,2] [] [] t153583 = true := by
  dsimp only [t153583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183482_ok,t183483_ok,t183484_ok]
  decide +kernel
def t153582 : CertTree := (.conflictDup 3 5 7 9)
theorem t153582_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,0,8,9,5,2] [] [] t153582 = true := by
  decide +kernel
def t153581 : CertTree := (.conflictDup 2 4 7 9)
theorem t153581_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,0,8,9,5,2] [] [] t153581 = true := by
  decide +kernel
def t153580 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153580_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,0,8,9,5,2] [11] [] t153580 = true := by
  decide +kernel
def t153579 : CertTree := (.conflictDup 5 7 7 9)
theorem t153579_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,9,8,11,5,2] [] [] t153579 = true := by
  decide +kernel
def t153578 : CertTree := (.conflictDup 3 5 6 8)
theorem t153578_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,9,8,0,5,2] [] [] t153578 = true := by
  decide +kernel
def t153577 : CertTree := (.conflictDup 2 4 6 8)
theorem t153577_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,9,8,0,5,2] [] [] t153577 = true := by
  decide +kernel
def t153576 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153576_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,9,8,0,5,2] [11] [] t153576 = true := by
  decide +kernel
def t153575 : CertTree := (.conflictDup 3 5 8 10)
theorem t153575_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,9,8,11,5,2] [] [] t153575 = true := by
  decide +kernel
def t153574 : CertTree := (.branch false t183479 [(2,t183480),(8,t183481)])
theorem t153574_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,9,8,0,5,2] [] [] t153574 = true := by
  dsimp only [t153574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183479_ok,t183480_ok,t183481_ok]
  decide +kernel
def t153573 : CertTree := (.conflictDup 2 4 6 8)
theorem t153573_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,9,8,0,5,2] [] [] t153573 = true := by
  decide +kernel
def t153572 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153572_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,9,8,0,5,2] [11] [] t153572 = true := by
  decide +kernel
def t153571 : CertTree := (.branch false t183476 [(2,t183477),(4,t183478)])
theorem t153571_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,11,8,10,5,2] [] [] t153571 = true := by
  dsimp only [t153571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183476_ok,t183477_ok,t183478_ok]
  decide +kernel
def t153570 : CertTree := (.conflictDup 3 5 8 11)
theorem t153570_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,0,8,10,5,2] [] [] t153570 = true := by
  decide +kernel
def t153569 : CertTree := (.conflictDup 2 4 8 11)
theorem t153569_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,0,8,10,5,2] [] [] t153569 = true := by
  decide +kernel
def t153568 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153568_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,0,8,10,5,2] [11] [] t153568 = true := by
  decide +kernel
def t153567 : CertTree := (.conflictDup 6 8 8 11)
theorem t153567_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,10,8,11,5,2] [] [] t153567 = true := by
  decide +kernel
def t153566 : CertTree := (.branch false t183473 [(2,t183474),(8,t183475)])
theorem t153566_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,10,8,0,5,2] [] [] t153566 = true := by
  dsimp only [t153566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183473_ok,t183474_ok,t183475_ok]
  decide +kernel
def t153565 : CertTree := (.conflictDup 1 4 6 8)
theorem t153565_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,10,8,0,5,2] [] [] t153565 = true := by
  decide +kernel
def t153564 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153564_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,10,8,0,5,2] [11] [] t153564 = true := by
  decide +kernel
def t153563 : CertTree := (.conflictDup 3 5 8 10)
theorem t153563_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,0,8,11,5,2] [] [] t153563 = true := by
  decide +kernel
def t153562 : CertTree := (.conflictDup 4 6 6 8)
theorem t153562_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,11,8,0,5,2] [] [] t153562 = true := by
  decide +kernel
def t153561 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t153561_ok : checkTreeNode 12 85 12 [3,1,11,6,10,9,0,8,0,5,2] [] [] t153561 = true := by
  decide +kernel
def t153560 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153560_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,0,8,0,5,2] [11] [] t153560 = true := by
  decide +kernel
def t153559 : CertTree := (.conflictDup 6 8 8 11)
theorem t153559_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,10,8,11,5,2] [] [] t153559 = true := by
  decide +kernel
def t153558 : CertTree := (.branch false t183470 [(2,t183471),(8,t183472)])
theorem t153558_ok : checkTreeNode 12 85 12 [3,1,0,6,9,11,10,8,0,5,2] [] [] t153558 = true := by
  dsimp only [t153558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183470_ok,t183471_ok,t183472_ok]
  decide +kernel
def t153557 : CertTree := (.conflictDup 1 4 6 8)
theorem t153557_ok : checkTreeNode 12 85 12 [3,1,11,6,9,0,10,8,0,5,2] [] [] t153557 = true := by
  decide +kernel
def t153556 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153556_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,10,8,0,5,2] [11] [] t153556 = true := by
  decide +kernel
def t153555 : CertTree := (.conflictDup 4 6 7 9)
theorem t153555_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,0,8,11,5,2] [] [] t153555 = true := by
  decide +kernel
def t153554 : CertTree := (.conflictDup 4 6 6 8)
theorem t153554_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,11,8,0,5,2] [] [] t153554 = true := by
  decide +kernel
def t153553 : CertTree := (.conflictDup 0 3 3 5)
theorem t153553_ok : checkTreeNode 12 85 12 [3,1,11,6,9,10,0,8,0,5,2] [] [] t153553 = true := by
  decide +kernel
def t153552 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153552_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,0,8,0,5,2] [11] [] t153552 = true := by
  decide +kernel
def t153551 : CertTree := (.conflictDup 5 7 7 9)
theorem t153551_ok : checkTreeNode 12 85 12 [3,1,0,6,0,11,8,10,9,5,2] [] [] t153551 = true := by
  decide +kernel
def t153550 : CertTree := (.branch false t183467 [(2,t183468),(5,t183469)])
theorem t153550_ok : checkTreeNode 12 85 12 [3,1,0,6,11,0,8,10,9,5,2] [] [] t153550 = true := by
  dsimp only [t153550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183467_ok,t183468_ok,t183469_ok]
  decide +kernel
def t153549 : CertTree := (.conflictDup 1 4 6 8)
theorem t153549_ok : checkTreeNode 12 85 12 [3,1,11,6,0,0,8,10,9,5,2] [] [] t153549 = true := by
  decide +kernel
def t153548 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t153548_ok : checkTreeNode 12 85 12 [3,1,0,6,0,0,8,10,9,5,2] [11] [] t153548 = true := by
  decide +kernel
def t153547 : CertTree := (.branch false t183464 [(2,t183465),(4,t183466)])
theorem t153547_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,11,9,5,2] [] [] t153547 = true := by
  dsimp only [t153547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183464_ok,t183465_ok,t183466_ok]
  decide +kernel
def t153546 : CertTree := (.branch false t183461 [(2,t183462),(7,t183463)])
theorem t153546_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,8,0,9,5,2] [] [] t153546 = true := by
  dsimp only [t153546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183461_ok,t183462_ok,t183463_ok]
  decide +kernel
def t153545 : CertTree := (.conflictDup 1 4 5 7)
theorem t153545_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,8,0,9,5,2] [] [] t153545 = true := by
  decide +kernel
def t153544 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153544_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,0,9,5,2] [11] [] t153544 = true := by
  decide +kernel
def t153543 : CertTree := (.conflictDup 5 7 8 11)
theorem t153543_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,9,11,5,2] [] [] t153543 = true := by
  decide +kernel
def t153542 : CertTree := (.conflictDup 3 5 6 8)
theorem t153542_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,8,9,0,5,2] [] [] t153542 = true := by
  decide +kernel
def t153541 : CertTree := (.conflictDup 2 4 6 8)
theorem t153541_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,8,9,0,5,2] [] [] t153541 = true := by
  decide +kernel
def t153540 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153540_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,9,0,5,2] [11] [] t153540 = true := by
  decide +kernel
def t153539 : CertTree := (.conflictDup 3 5 8 10)
theorem t153539_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,8,9,11,5,2] [] [] t153539 = true := by
  decide +kernel
def t153538 : CertTree := (.branch false t183458 [(2,t183459),(8,t183460)])
theorem t153538_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,8,9,0,5,2] [] [] t153538 = true := by
  dsimp only [t153538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183458_ok,t183459_ok,t183460_ok]
  decide +kernel
def t153537 : CertTree := (.conflictDup 2 4 6 8)
theorem t153537_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,8,9,0,5,2] [] [] t153537 = true := by
  decide +kernel
def t153536 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153536_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,8,9,0,5,2] [11] [] t153536 = true := by
  decide +kernel
def t153535 : CertTree := (.conflictDup 6 8 8 11)
theorem t153535_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,8,10,11,5,2] [] [] t153535 = true := by
  decide +kernel
def t153534 : CertTree := (.conflictDup 3 5 5 7)
theorem t153534_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,8,10,0,5,2] [] [] t153534 = true := by
  decide +kernel
def t153533 : CertTree := (.conflictDup 1 4 6 8)
theorem t153533_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,8,10,0,5,2] [] [] t153533 = true := by
  decide +kernel
def t153532 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153532_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,8,10,0,5,2] [11] [] t153532 = true := by
  decide +kernel
def t153531 : CertTree := (.conflictDup 3 5 8 10)
theorem t153531_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,8,0,11,5,2] [] [] t153531 = true := by
  decide +kernel
def t153530 : CertTree := (.conflictDup 4 6 6 8)
theorem t153530_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,8,11,0,5,2] [] [] t153530 = true := by
  decide +kernel
def t153529 : CertTree := (.conflictDup 2 4 5 7)
theorem t153529_ok : checkTreeNode 12 85 12 [3,1,11,6,10,9,8,0,0,5,2] [] [] t153529 = true := by
  decide +kernel
def t153528 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153528_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,8,0,0,5,2] [11] [] t153528 = true := by
  decide +kernel
def t153527 : CertTree := (.conflictDup 6 8 8 11)
theorem t153527_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,8,10,11,5,2] [] [] t153527 = true := by
  decide +kernel
def t153526 : CertTree := (.branch false t183455 [(2,t183456),(8,t183457)])
theorem t153526_ok : checkTreeNode 12 85 12 [3,1,0,6,9,11,8,10,0,5,2] [] [] t153526 = true := by
  dsimp only [t153526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183455_ok,t183456_ok,t183457_ok]
  decide +kernel
def t153525 : CertTree := (.conflictDup 1 4 6 8)
theorem t153525_ok : checkTreeNode 12 85 12 [3,1,11,6,9,0,8,10,0,5,2] [] [] t153525 = true := by
  decide +kernel
def t153524 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153524_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,8,10,0,5,2] [11] [] t153524 = true := by
  decide +kernel
def t153523 : CertTree := (.conflictDup 5 7 8 11)
theorem t153523_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,8,0,11,5,2] [] [] t153523 = true := by
  decide +kernel
def t153522 : CertTree := (.conflictDup 4 6 6 8)
theorem t153522_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,8,11,0,5,2] [] [] t153522 = true := by
  decide +kernel
def t153521 : CertTree := (.conflictDup 1 4 5 7)
theorem t153521_ok : checkTreeNode 12 85 12 [3,1,11,6,9,10,8,0,0,5,2] [] [] t153521 = true := by
  decide +kernel
def t153520 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153520_ok : checkTreeNode 12 85 12 [3,1,0,6,9,10,8,0,0,5,2] [11] [] t153520 = true := by
  decide +kernel
def t153519 : CertTree := (.conflictDup 5 7 7 9)
theorem t153519_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,11,10,9,5,2] [] [] t153519 = true := by
  decide +kernel
def t153518 : CertTree := (.conflictDup 4 6 7 9)
theorem t153518_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,0,10,9,5,2] [] [] t153518 = true := by
  decide +kernel
def t153517 : CertTree := (.dual 10000 [(3333,p 0xf1ce61a2948),(3334,p 0x39ce)] [])
theorem t153517_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,0,10,9,5,2] [] [] t153517 = true := by
  decide +kernel
def t153516 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153516_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,0,10,9,5,2] [11] [] t153516 = true := by
  decide +kernel
def t153515 : CertTree := (.branch false t183452 [(2,t183453),(4,t183454)])
theorem t153515_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,11,9,5,2] [] [] t153515 = true := by
  dsimp only [t153515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183452_ok,t183453_ok,t183454_ok]
  decide +kernel
def t153514 : CertTree := (.branch false t183449 [(2,t183450),(7,t183451)])
theorem t153514_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,10,0,9,5,2] [] [] t153514 = true := by
  dsimp only [t153514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183449_ok,t183450_ok,t183451_ok]
  decide +kernel
def t153513 : CertTree := (.conflictDup 1 4 5 7)
theorem t153513_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,10,0,9,5,2] [] [] t153513 = true := by
  decide +kernel
def t153512 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153512_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,0,9,5,2] [11] [] t153512 = true := by
  decide +kernel
def t153511 : CertTree := (.conflictDup 5 7 7 9)
theorem t153511_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,11,9,10,5,2] [] [] t153511 = true := by
  decide +kernel
def t153510 : CertTree := (.conflictDup 3 5 8 11)
theorem t153510_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,0,9,10,5,2] [] [] t153510 = true := by
  decide +kernel
def t153509 : CertTree := (.conflictDup 2 4 8 11)
theorem t153509_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,0,9,10,5,2] [] [] t153509 = true := by
  decide +kernel
def t153508 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153508_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,0,9,10,5,2] [11] [] t153508 = true := by
  decide +kernel
def t153507 : CertTree := (.conflictDup 5 7 8 11)
theorem t153507_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,9,11,5,2] [] [] t153507 = true := by
  decide +kernel
def t153506 : CertTree := (.conflictDup 4 6 6 8)
theorem t153506_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,10,9,0,5,2] [] [] t153506 = true := by
  decide +kernel
def t153505 : CertTree := (.conflictDup 1 4 5 7)
theorem t153505_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,10,9,0,5,2] [] [] t153505 = true := by
  decide +kernel
def t153504 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153504_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,9,0,5,2] [11] [] t153504 = true := by
  decide +kernel
def t153503 : CertTree := (.conflictDup 4 6 8 11)
theorem t153503_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,0,9,11,5,2] [] [] t153503 = true := by
  decide +kernel
def t153502 : CertTree := (.branch false t183446 [(2,t183447),(8,t183448)])
theorem t153502_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,11,9,0,5,2] [] [] t153502 = true := by
  dsimp only [t153502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183446_ok,t183447_ok,t183448_ok]
  decide +kernel
def t153501 : CertTree := (.conflictDup 1 4 4 6)
theorem t153501_ok : checkTreeNode 12 85 12 [3,1,11,6,10,8,0,9,0,5,2] [] [] t153501 = true := by
  decide +kernel
def t153500 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153500_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,0,9,0,5,2] [11] [] t153500 = true := by
  decide +kernel
def t153499 : CertTree := (.branch false t183443 [(2,t183444),(4,t183445)])
theorem t153499_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,9,10,11,5,2] [] [] t153499 = true := by
  dsimp only [t153499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183443_ok,t183444_ok,t183445_ok]
  decide +kernel
def t153498 : CertTree := (.conflictDup 4 6 6 8)
theorem t153498_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,9,10,0,5,2] [] [] t153498 = true := by
  decide +kernel
def t153497 : CertTree := (.conflictDup 2 4 5 7)
theorem t153497_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,9,10,0,5,2] [] [] t153497 = true := by
  decide +kernel
def t153496 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153496_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,9,10,0,5,2] [11] [] t153496 = true := by
  decide +kernel
def t153495 : CertTree := (.conflictDup 4 6 8 11)
theorem t153495_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,9,0,11,5,2] [] [] t153495 = true := by
  decide +kernel
def t153494 : CertTree := (.branch false t183440 [(2,t183441),(8,t183442)])
theorem t153494_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,9,11,0,5,2] [] [] t153494 = true := by
  dsimp only [t153494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183440_ok,t183441_ok,t183442_ok]
  decide +kernel
def t153493 : CertTree := (.conflictDup 2 4 5 7)
theorem t153493_ok : checkTreeNode 12 85 12 [3,1,11,6,10,8,9,0,0,5,2] [] [] t153493 = true := by
  decide +kernel
def t153492 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153492_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,9,0,0,5,2] [11] [] t153492 = true := by
  decide +kernel
def t153491 : CertTree := (.branch false t183437 [(2,t183438),(6,t183439)])
theorem t153491_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,0,10,11,5,2] [] [] t153491 = true := by
  dsimp only [t153491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183437_ok,t183438_ok,t183439_ok]
  decide +kernel
def t153490 : CertTree := (.branch false t183434 [(2,t183435),(8,t183436)])
theorem t153490_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,11,10,0,5,2] [] [] t153490 = true := by
  dsimp only [t153490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183434_ok,t183435_ok,t183436_ok]
  decide +kernel
def t153489 : CertTree := (.conflictDup 2 4 4 6)
theorem t153489_ok : checkTreeNode 12 85 12 [3,1,11,6,9,8,0,10,0,5,2] [] [] t153489 = true := by
  decide +kernel
def t153488 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153488_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,0,10,0,5,2] [11] [] t153488 = true := by
  decide +kernel
def t153487 : CertTree := (.conflictDup 5 7 8 11)
theorem t153487_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,10,0,11,5,2] [] [] t153487 = true := by
  decide +kernel
def t153486 : CertTree := (.branch false t183431 [(2,t183432),(8,t183433)])
theorem t153486_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,10,11,0,5,2] [] [] t153486 = true := by
  dsimp only [t153486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183431_ok,t183432_ok,t183433_ok]
  decide +kernel
def t153485 : CertTree := (.conflictDup 1 4 5 7)
theorem t153485_ok : checkTreeNode 12 85 12 [3,1,11,6,9,8,10,0,0,5,2] [] [] t153485 = true := by
  decide +kernel
def t153484 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153484_ok : checkTreeNode 12 85 12 [3,1,0,6,9,8,10,0,0,5,2] [11] [] t153484 = true := by
  decide +kernel
def t153483 : CertTree := (.branch false t183428 [(2,t183429),(5,t183430)])
theorem t153483_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,11,9,10,5,2] [] [] t153483 = true := by
  dsimp only [t153483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183428_ok,t183429_ok,t183430_ok]
  decide +kernel
def t153482 : CertTree := (.conflictDup 4 6 7 9)
theorem t153482_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,0,9,10,5,2] [] [] t153482 = true := by
  decide +kernel
def t153481 : CertTree := (.conflictDup 2 4 8 11)
theorem t153481_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,0,9,10,5,2] [] [] t153481 = true := by
  decide +kernel
def t153480 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153480_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,0,9,10,5,2] [11] [] t153480 = true := by
  decide +kernel
def t153479 : CertTree := (.branch false t183425 [(2,t183426),(5,t183427)])
theorem t153479_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,10,9,11,5,2] [] [] t153479 = true := by
  dsimp only [t153479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183425_ok,t183426_ok,t183427_ok]
  decide +kernel
def t153478 : CertTree := (.conflictDup 4 6 6 8)
theorem t153478_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,10,9,0,5,2] [] [] t153478 = true := by
  decide +kernel
def t153477 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t153477_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,10,9,0,5,2] [] [] t153477 = true := by
  decide +kernel
def t153476 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153476_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,10,9,0,5,2] [11] [] t153476 = true := by
  decide +kernel
def t153475 : CertTree := (.conflictDup 4 6 8 11)
theorem t153475_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,0,9,11,5,2] [] [] t153475 = true := by
  decide +kernel
def t153474 : CertTree := (.branch false t183422 [(2,t183423),(8,t183424)])
theorem t153474_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,11,9,0,5,2] [] [] t153474 = true := by
  dsimp only [t153474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183422_ok,t183423_ok,t183424_ok]
  decide +kernel
def t153473 : CertTree := (.conflictDup 1 4 4 6)
theorem t153473_ok : checkTreeNode 12 85 12 [3,1,11,6,8,10,0,9,0,5,2] [] [] t153473 = true := by
  decide +kernel
def t153472 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153472_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,0,9,0,5,2] [11] [] t153472 = true := by
  decide +kernel
def t153471 : CertTree := (.branch false t183419 [(2,t183420),(5,t183421)])
theorem t153471_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,9,11,10,5,2] [] [] t153471 = true := by
  dsimp only [t153471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183419_ok,t183420_ok,t183421_ok]
  decide +kernel
def t153470 : CertTree := (.branch false t183416 [(2,t183417),(7,t183418)])
theorem t153470_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,9,0,10,5,2] [] [] t153470 = true := by
  dsimp only [t153470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183416_ok,t183417_ok,t183418_ok]
  decide +kernel
def t153469 : CertTree := (.conflictDup 2 4 8 11)
theorem t153469_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,9,0,10,5,2] [] [] t153469 = true := by
  decide +kernel
def t153468 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153468_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,9,0,10,5,2] [11] [] t153468 = true := by
  decide +kernel
def t153467 : CertTree := (.branch false t183413 [(2,t183414),(5,t183415)])
theorem t153467_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,9,10,11,5,2] [] [] t153467 = true := by
  dsimp only [t153467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183413_ok,t183414_ok,t183415_ok]
  decide +kernel
def t153466 : CertTree := (.conflictDup 4 6 6 8)
theorem t153466_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,9,10,0,5,2] [] [] t153466 = true := by
  decide +kernel
def t153465 : CertTree := (.dual 4 [(1,p 0x1725281e398a)] [])
theorem t153465_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,9,10,0,5,2] [] [] t153465 = true := by
  decide +kernel
def t153464 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153464_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,9,10,0,5,2] [11] [] t153464 = true := by
  decide +kernel
def t153463 : CertTree := (.conflictDup 4 6 8 11)
theorem t153463_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,9,0,11,5,2] [] [] t153463 = true := by
  decide +kernel
def t153462 : CertTree := (.branch false t183410 [(2,t183411),(8,t183412)])
theorem t153462_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,9,11,0,5,2] [] [] t153462 = true := by
  dsimp only [t153462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183410_ok,t183411_ok,t183412_ok]
  decide +kernel
def t153461 : CertTree := (.conflictDup 1 4 4 6)
theorem t153461_ok : checkTreeNode 12 85 12 [3,1,11,6,8,10,9,0,0,5,2] [] [] t153461 = true := by
  decide +kernel
def t153460 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153460_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,9,0,0,5,2] [11] [] t153460 = true := by
  decide +kernel
def t153459 : CertTree := (.branch false t183407 [(2,t183408),(6,t183409)])
theorem t153459_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,0,10,11,5,2] [] [] t153459 = true := by
  dsimp only [t153459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183407_ok,t183408_ok,t183409_ok]
  decide +kernel
def t153458 : CertTree := (.branch false t183404 [(2,t183405),(8,t183406)])
theorem t153458_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,11,10,0,5,2] [] [] t153458 = true := by
  dsimp only [t153458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183404_ok,t183405_ok,t183406_ok]
  decide +kernel
def t153457 : CertTree := (.conflictDup 2 4 4 6)
theorem t153457_ok : checkTreeNode 12 85 12 [3,1,11,6,8,9,0,10,0,5,2] [] [] t153457 = true := by
  decide +kernel
def t153456 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153456_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,0,10,0,5,2] [11] [] t153456 = true := by
  decide +kernel
def t153455 : CertTree := (.branch false t183401 [(2,t183402),(7,t183403)])
theorem t153455_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,10,0,11,5,2] [] [] t153455 = true := by
  dsimp only [t153455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183401_ok,t183402_ok,t183403_ok]
  decide +kernel
def t153454 : CertTree := (.branch false t183398 [(2,t183399),(8,t183400)])
theorem t153454_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,10,11,0,5,2] [] [] t153454 = true := by
  dsimp only [t153454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183398_ok,t183399_ok,t183400_ok]
  decide +kernel
def t153453 : CertTree := (.conflictDup 2 4 4 6)
theorem t153453_ok : checkTreeNode 12 85 12 [3,1,11,6,8,9,10,0,0,5,2] [] [] t153453 = true := by
  decide +kernel
def t153452 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153452_ok : checkTreeNode 12 85 12 [3,1,0,6,8,9,10,0,0,5,2] [11] [] t153452 = true := by
  decide +kernel
def t114004 : CertTree := (.branch false t153584 [(2,t153585),(4,t153586),(5,t153587)])
theorem t114004_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,10,8,9,5,2] [] [] t114004 = true := by
  dsimp only [t114004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153584_ok,t153585_ok,t153586_ok,t153587_ok]
  decide +kernel
def t114003 : CertTree := (.branch false t153580 [(2,t153581),(4,t153582),(6,t153583)])
theorem t114003_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,0,8,9,5,2] [] [] t114003 = true := by
  dsimp only [t114003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153580_ok,t153581_ok,t153582_ok,t153583_ok]
  decide +kernel
def t114002 : CertTree := (.conflictDup 3 5 8 11)
theorem t114002_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,0,8,9,5,2] [] [] t114002 = true := by
  decide +kernel
def t114001 : CertTree := (.conflictDup 2 4 8 11)
theorem t114001_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,0,8,9,5,2] [] [] t114001 = true := by
  decide +kernel
def t114000 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t114000_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,0,8,9,5,2] [10] [] t114000 = true := by
  decide +kernel
def t113999 : CertTree := (.conflictDup 6 8 8 11)
theorem t113999_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,9,8,10,5,2] [] [] t113999 = true := by
  decide +kernel
def t113998 : CertTree := (.branch false t153576 [(2,t153577),(4,t153578),(8,t153579)])
theorem t113998_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,9,8,0,5,2] [] [] t113998 = true := by
  dsimp only [t113998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153576_ok,t153577_ok,t153578_ok,t153579_ok]
  decide +kernel
def t113997 : CertTree := (.branch false t153572 [(2,t153573),(5,t153574),(8,t153575)])
theorem t113997_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,9,8,0,5,2] [] [] t113997 = true := by
  dsimp only [t113997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153572_ok,t153573_ok,t153574_ok,t153575_ok]
  decide +kernel
def t113996 : CertTree := (.conflictDup 1 4 6 8)
theorem t113996_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,9,8,0,5,2] [] [] t113996 = true := by
  decide +kernel
def t113995 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113995_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,9,8,0,5,2] [10] [] t113995 = true := by
  decide +kernel
def t113994 : CertTree := (.branch false t153568 [(2,t153569),(4,t153570),(6,t153571)])
theorem t113994_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,0,8,10,5,2] [] [] t113994 = true := by
  dsimp only [t113994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153568_ok,t153569_ok,t153570_ok,t153571_ok]
  decide +kernel
def t113993 : CertTree := (.branch false t153564 [(2,t153565),(4,t153566),(8,t153567)])
theorem t113993_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,10,8,0,5,2] [] [] t113993 = true := by
  dsimp only [t113993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153564_ok,t153565_ok,t153566_ok,t153567_ok]
  decide +kernel
def t113992 : CertTree := (.branch false t153560 [(2,t153561),(6,t153562),(8,t153563)])
theorem t113992_ok : checkTreeNode 12 85 11 [3,1,0,6,10,9,0,8,0,5,2] [] [] t113992 = true := by
  dsimp only [t113992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153560_ok,t153561_ok,t153562_ok,t153563_ok]
  decide +kernel
def t113991 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t113991_ok : checkTreeNode 12 85 11 [3,1,10,6,0,9,0,8,0,5,2] [] [] t113991 = true := by
  decide +kernel
def t113990 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113990_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,0,8,0,5,2] [10] [] t113990 = true := by
  decide +kernel
def t113989 : CertTree := (.conflictDup 3 5 8 10)
theorem t113989_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,0,8,10,5,2] [] [] t113989 = true := by
  decide +kernel
def t113988 : CertTree := (.branch false t153556 [(2,t153557),(5,t153558),(8,t153559)])
theorem t113988_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,10,8,0,5,2] [] [] t113988 = true := by
  dsimp only [t113988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153556_ok,t153557_ok,t153558_ok,t153559_ok]
  decide +kernel
def t113987 : CertTree := (.branch false t153552 [(2,t153553),(6,t153554),(8,t153555)])
theorem t113987_ok : checkTreeNode 12 85 11 [3,1,0,6,9,10,0,8,0,5,2] [] [] t113987 = true := by
  dsimp only [t113987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153552_ok,t153553_ok,t153554_ok,t153555_ok]
  decide +kernel
def t113986 : CertTree := (.dual 3 [(1,p 0xb4a489e318a)] [])
theorem t113986_ok : checkTreeNode 12 85 11 [3,1,10,6,9,0,0,8,0,5,2] [] [] t113986 = true := by
  decide +kernel
def t113985 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113985_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,0,8,0,5,2] [10] [] t113985 = true := by
  decide +kernel
def t113984 : CertTree := (.branch false t153548 [(2,t153549),(4,t153550),(5,t153551)])
theorem t113984_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,10,9,5,2] [] [] t113984 = true := by
  dsimp only [t113984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153548_ok,t153549_ok,t153550_ok,t153551_ok]
  decide +kernel
def t113983 : CertTree := (.branch false t153544 [(2,t153545),(4,t153546),(7,t153547)])
theorem t113983_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,8,0,9,5,2] [] [] t113983 = true := by
  dsimp only [t113983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153544_ok,t153545_ok,t153546_ok,t153547_ok]
  decide +kernel
def t113982 : CertTree := (.conflictDup 3 5 8 11)
theorem t113982_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,8,0,9,5,2] [] [] t113982 = true := by
  decide +kernel
def t113981 : CertTree := (.conflictDup 2 4 8 11)
theorem t113981_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,8,0,9,5,2] [] [] t113981 = true := by
  decide +kernel
def t113980 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113980_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,0,9,5,2] [10] [] t113980 = true := by
  decide +kernel
def t113979 : CertTree := (.conflictDup 6 8 8 11)
theorem t113979_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,9,10,5,2] [] [] t113979 = true := by
  decide +kernel
def t113978 : CertTree := (.branch false t153540 [(2,t153541),(4,t153542),(8,t153543)])
theorem t113978_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,8,9,0,5,2] [] [] t113978 = true := by
  dsimp only [t113978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153540_ok,t153541_ok,t153542_ok,t153543_ok]
  decide +kernel
def t113977 : CertTree := (.branch false t153536 [(2,t153537),(5,t153538),(8,t153539)])
theorem t113977_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,8,9,0,5,2] [] [] t113977 = true := by
  dsimp only [t113977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153536_ok,t153537_ok,t153538_ok,t153539_ok]
  decide +kernel
def t113976 : CertTree := (.conflictDup 1 4 6 8)
theorem t113976_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,8,9,0,5,2] [] [] t113976 = true := by
  decide +kernel
def t113975 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113975_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,9,0,5,2] [10] [] t113975 = true := by
  decide +kernel
def t113974 : CertTree := (.conflictDup 5 7 8 11)
theorem t113974_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,8,0,10,5,2] [] [] t113974 = true := by
  decide +kernel
def t113973 : CertTree := (.branch false t153532 [(2,t153533),(4,t153534),(8,t153535)])
theorem t113973_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,8,10,0,5,2] [] [] t113973 = true := by
  dsimp only [t113973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153532_ok,t153533_ok,t153534_ok,t153535_ok]
  decide +kernel
def t113972 : CertTree := (.branch false t153528 [(2,t153529),(7,t153530),(8,t153531)])
theorem t113972_ok : checkTreeNode 12 85 11 [3,1,0,6,10,9,8,0,0,5,2] [] [] t113972 = true := by
  dsimp only [t113972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153528_ok,t153529_ok,t153530_ok,t153531_ok]
  decide +kernel
def t113971 : CertTree := (.conflictDup 1 4 5 7)
theorem t113971_ok : checkTreeNode 12 85 11 [3,1,10,6,0,9,8,0,0,5,2] [] [] t113971 = true := by
  decide +kernel
def t113970 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113970_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,8,0,0,5,2] [10] [] t113970 = true := by
  decide +kernel
def t113969 : CertTree := (.conflictDup 3 5 8 10)
theorem t113969_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,8,0,10,5,2] [] [] t113969 = true := by
  decide +kernel
def t113968 : CertTree := (.branch false t153524 [(2,t153525),(5,t153526),(8,t153527)])
theorem t113968_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,8,10,0,5,2] [] [] t113968 = true := by
  dsimp only [t113968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153524_ok,t153525_ok,t153526_ok,t153527_ok]
  decide +kernel
def t113967 : CertTree := (.branch false t153520 [(2,t153521),(7,t153522),(8,t153523)])
theorem t113967_ok : checkTreeNode 12 85 11 [3,1,0,6,9,10,8,0,0,5,2] [] [] t113967 = true := by
  dsimp only [t113967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153520_ok,t153521_ok,t153522_ok,t153523_ok]
  decide +kernel
def t113966 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t113966_ok : checkTreeNode 12 85 11 [3,1,10,6,9,0,8,0,0,5,2] [] [] t113966 = true := by
  decide +kernel
def t113965 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113965_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,8,0,0,5,2] [10] [] t113965 = true := by
  decide +kernel
def t113964 : CertTree := (.branch false t153516 [(2,t153517),(4,t153518),(6,t153519)])
theorem t113964_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,10,9,5,2] [] [] t113964 = true := by
  dsimp only [t113964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153516_ok,t153517_ok,t153518_ok,t153519_ok]
  decide +kernel
def t113963 : CertTree := (.branch false t153512 [(2,t153513),(4,t153514),(7,t153515)])
theorem t113963_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,10,0,9,5,2] [] [] t113963 = true := by
  dsimp only [t113963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153512_ok,t153513_ok,t153514_ok,t153515_ok]
  decide +kernel
def t113962 : CertTree := (.conflictDup 3 5 8 11)
theorem t113962_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,0,0,9,5,2] [] [] t113962 = true := by
  decide +kernel
def t113961 : CertTree := (.conflictDup 2 4 8 11)
theorem t113961_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,0,0,9,5,2] [] [] t113961 = true := by
  decide +kernel
def t113960 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t113960_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,0,9,5,2] [10] [] t113960 = true := by
  decide +kernel
def t113959 : CertTree := (.branch false t153508 [(2,t153509),(4,t153510),(6,t153511)])
theorem t113959_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,9,10,5,2] [] [] t113959 = true := by
  dsimp only [t113959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153508_ok,t153509_ok,t153510_ok,t153511_ok]
  decide +kernel
def t113958 : CertTree := (.branch false t153504 [(2,t153505),(4,t153506),(8,t153507)])
theorem t113958_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,10,9,0,5,2] [] [] t113958 = true := by
  dsimp only [t113958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153504_ok,t153505_ok,t153506_ok,t153507_ok]
  decide +kernel
def t113957 : CertTree := (.branch false t153500 [(2,t153501),(6,t153502),(8,t153503)])
theorem t113957_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,0,9,0,5,2] [] [] t113957 = true := by
  dsimp only [t113957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153500_ok,t153501_ok,t153502_ok,t153503_ok]
  decide +kernel
def t113956 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t113956_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,0,9,0,5,2] [] [] t113956 = true := by
  decide +kernel
def t113955 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113955_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,9,0,5,2] [10] [] t113955 = true := by
  decide +kernel
def t113954 : CertTree := (.conflictDup 5 7 8 11)
theorem t113954_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,9,0,10,5,2] [] [] t113954 = true := by
  decide +kernel
def t113953 : CertTree := (.branch false t153496 [(2,t153497),(4,t153498),(8,t153499)])
theorem t113953_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,9,10,0,5,2] [] [] t113953 = true := by
  dsimp only [t113953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153496_ok,t153497_ok,t153498_ok,t153499_ok]
  decide +kernel
def t113952 : CertTree := (.branch false t153492 [(2,t153493),(7,t153494),(8,t153495)])
theorem t113952_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,9,0,0,5,2] [] [] t113952 = true := by
  dsimp only [t113952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153492_ok,t153493_ok,t153494_ok,t153495_ok]
  decide +kernel
def t113951 : CertTree := (.conflictDup 1 4 5 7)
theorem t113951_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,9,0,0,5,2] [] [] t113951 = true := by
  decide +kernel
def t113950 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113950_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,9,0,0,5,2] [10] [] t113950 = true := by
  decide +kernel
def t113949 : CertTree := (.conflictDup 4 6 8 11)
theorem t113949_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,0,10,5,2] [] [] t113949 = true := by
  decide +kernel
def t113948 : CertTree := (.branch false t153488 [(2,t153489),(6,t153490),(8,t153491)])
theorem t113948_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,10,0,5,2] [] [] t113948 = true := by
  dsimp only [t113948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153488_ok,t153489_ok,t153490_ok,t153491_ok]
  decide +kernel
def t113947 : CertTree := (.branch false t153484 [(2,t153485),(7,t153486),(8,t153487)])
theorem t113947_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,10,0,0,5,2] [] [] t113947 = true := by
  dsimp only [t113947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153484_ok,t153485_ok,t153486_ok,t153487_ok]
  decide +kernel
def t113946 : CertTree := (.conflictDup 1 4 4 6)
theorem t113946_ok : checkTreeNode 12 85 11 [3,1,10,6,9,8,0,0,0,5,2] [] [] t113946 = true := by
  decide +kernel
def t113945 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t113945_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,0,0,5,2] [10] [] t113945 = true := by
  decide +kernel
def t113944 : CertTree := (.branch false t153480 [(2,t153481),(5,t153482),(6,t153483)])
theorem t113944_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,0,9,10,5,2] [] [] t113944 = true := by
  dsimp only [t113944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153480_ok,t153481_ok,t153482_ok,t153483_ok]
  decide +kernel
def t113943 : CertTree := (.branch false t153476 [(2,t153477),(5,t153478),(8,t153479)])
theorem t113943_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,10,9,0,5,2] [] [] t113943 = true := by
  dsimp only [t113943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153476_ok,t153477_ok,t153478_ok,t153479_ok]
  decide +kernel
def t113942 : CertTree := (.branch false t153472 [(2,t153473),(6,t153474),(8,t153475)])
theorem t113942_ok : checkTreeNode 12 85 11 [3,1,0,6,8,10,0,9,0,5,2] [] [] t113942 = true := by
  dsimp only [t113942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153472_ok,t153473_ok,t153474_ok,t153475_ok]
  decide +kernel
def t113941 : CertTree := (.conflictDup 0 3 3 5)
theorem t113941_ok : checkTreeNode 12 85 11 [3,1,10,6,8,0,0,9,0,5,2] [] [] t113941 = true := by
  decide +kernel
def t113940 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113940_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,0,9,0,5,2] [10] [] t113940 = true := by
  decide +kernel
def t113939 : CertTree := (.branch false t153468 [(2,t153469),(5,t153470),(7,t153471)])
theorem t113939_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,9,0,10,5,2] [] [] t113939 = true := by
  dsimp only [t113939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153468_ok,t153469_ok,t153470_ok,t153471_ok]
  decide +kernel
def t113938 : CertTree := (.branch false t153464 [(2,t153465),(5,t153466),(8,t153467)])
theorem t113938_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,9,10,0,5,2] [] [] t113938 = true := by
  dsimp only [t113938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153464_ok,t153465_ok,t153466_ok,t153467_ok]
  decide +kernel
def t113937 : CertTree := (.branch false t153460 [(2,t153461),(7,t153462),(8,t153463)])
theorem t113937_ok : checkTreeNode 12 85 11 [3,1,0,6,8,10,9,0,0,5,2] [] [] t113937 = true := by
  dsimp only [t113937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153460_ok,t153461_ok,t153462_ok,t153463_ok]
  decide +kernel
def t113936 : CertTree := (.conflictDup 0 3 3 5)
theorem t113936_ok : checkTreeNode 12 85 11 [3,1,10,6,8,0,9,0,0,5,2] [] [] t113936 = true := by
  decide +kernel
def t113935 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113935_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,9,0,0,5,2] [10] [] t113935 = true := by
  decide +kernel
def t113934 : CertTree := (.conflictDup 4 6 8 11)
theorem t113934_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,0,10,5,2] [] [] t113934 = true := by
  decide +kernel
def t113933 : CertTree := (.branch false t153456 [(2,t153457),(6,t153458),(8,t153459)])
theorem t113933_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,10,0,5,2] [] [] t113933 = true := by
  dsimp only [t113933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153456_ok,t153457_ok,t153458_ok,t153459_ok]
  decide +kernel
def t113932 : CertTree := (.branch false t153452 [(2,t153453),(7,t153454),(8,t153455)])
theorem t113932_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,10,0,0,5,2] [] [] t113932 = true := by
  dsimp only [t113932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153452_ok,t153453_ok,t153454_ok,t153455_ok]
  decide +kernel
def t113931 : CertTree := (.conflictDup 1 4 4 6)
theorem t113931_ok : checkTreeNode 12 85 11 [3,1,10,6,8,9,0,0,0,5,2] [] [] t113931 = true := by
  decide +kernel
def t113930 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t113930_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,0,0,5,2] [10] [] t113930 = true := by
  decide +kernel
def t75067 : CertTree := (.branch false t114000 [(2,t114001),(4,t114002),(5,t114003),(6,t114004)])
theorem t75067_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,0,8,9,5,2] [] [] t75067 = true := by
  dsimp only [t75067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114000_ok,t114001_ok,t114002_ok,t114003_ok,t114004_ok]
  decide +kernel
def t75066 : CertTree := (.branch false t113995 [(2,t113996),(4,t113997),(5,t113998),(8,t113999)])
theorem t75066_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,9,8,0,5,2] [] [] t75066 = true := by
  dsimp only [t75066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113995_ok,t113996_ok,t113997_ok,t113998_ok,t113999_ok]
  decide +kernel
def t75065 : CertTree := (.branch false t113990 [(2,t113991),(4,t113992),(6,t113993),(8,t113994)])
theorem t75065_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,0,8,0,5,2] [] [] t75065 = true := by
  dsimp only [t75065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113990_ok,t113991_ok,t113992_ok,t113993_ok,t113994_ok]
  decide +kernel
def t75064 : CertTree := (.branch false t113985 [(2,t113986),(5,t113987),(6,t113988),(8,t113989)])
theorem t75064_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,0,8,0,5,2] [] [] t75064 = true := by
  dsimp only [t75064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113985_ok,t113986_ok,t113987_ok,t113988_ok,t113989_ok]
  decide +kernel
def t75063 : CertTree := (.dual 4 [(1,p 0x172528226962948),(2,p 0x79a294a)] [])
theorem t75063_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,0,8,0,5,2] [] [] t75063 = true := by
  decide +kernel
def t75062 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t75062_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,0,8,0,5,2] [9] [] t75062 = true := by
  decide +kernel
def t75061 : CertTree := (.branch false t113980 [(2,t113981),(4,t113982),(5,t113983),(7,t113984)])
theorem t75061_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,8,0,9,5,2] [] [] t75061 = true := by
  dsimp only [t75061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113980_ok,t113981_ok,t113982_ok,t113983_ok,t113984_ok]
  decide +kernel
def t75060 : CertTree := (.branch false t113975 [(2,t113976),(4,t113977),(5,t113978),(8,t113979)])
theorem t75060_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,8,9,0,5,2] [] [] t75060 = true := by
  dsimp only [t75060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113975_ok,t113976_ok,t113977_ok,t113978_ok,t113979_ok]
  decide +kernel
def t75059 : CertTree := (.branch false t113970 [(2,t113971),(4,t113972),(7,t113973),(8,t113974)])
theorem t75059_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,8,0,0,5,2] [] [] t75059 = true := by
  dsimp only [t75059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113970_ok,t113971_ok,t113972_ok,t113973_ok,t113974_ok]
  decide +kernel
def t75058 : CertTree := (.branch false t113965 [(2,t113966),(5,t113967),(7,t113968),(8,t113969)])
theorem t75058_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,8,0,0,5,2] [] [] t75058 = true := by
  dsimp only [t75058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113965_ok,t113966_ok,t113967_ok,t113968_ok,t113969_ok]
  decide +kernel
def t75057 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t75057_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,8,0,0,5,2] [] [] t75057 = true := by
  decide +kernel
def t75056 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75056_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,8,0,0,5,2] [9] [] t75056 = true := by
  decide +kernel
def t75055 : CertTree := (.branch false t113960 [(2,t113961),(4,t113962),(6,t113963),(7,t113964)])
theorem t75055_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,0,9,5,2] [] [] t75055 = true := by
  dsimp only [t75055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113960_ok,t113961_ok,t113962_ok,t113963_ok,t113964_ok]
  decide +kernel
def t75054 : CertTree := (.branch false t113955 [(2,t113956),(4,t113957),(6,t113958),(8,t113959)])
theorem t75054_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,9,0,5,2] [] [] t75054 = true := by
  dsimp only [t75054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113955_ok,t113956_ok,t113957_ok,t113958_ok,t113959_ok]
  decide +kernel
def t75053 : CertTree := (.branch false t113950 [(2,t113951),(4,t113952),(7,t113953),(8,t113954)])
theorem t75053_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,9,0,0,5,2] [] [] t75053 = true := by
  dsimp only [t75053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113950_ok,t113951_ok,t113952_ok,t113953_ok,t113954_ok]
  decide +kernel
def t75052 : CertTree := (.branch false t113945 [(2,t113946),(6,t113947),(7,t113948),(8,t113949)])
theorem t75052_ok : checkTreeNode 12 85 10 [3,1,0,6,9,8,0,0,0,5,2] [] [] t75052 = true := by
  dsimp only [t75052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113945_ok,t113946_ok,t113947_ok,t113948_ok,t113949_ok]
  decide +kernel
def t75051 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t75051_ok : checkTreeNode 12 85 10 [3,1,9,6,0,8,0,0,0,5,2] [] [] t75051 = true := by
  decide +kernel
def t75050 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75050_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,0,0,5,2] [9] [] t75050 = true := by
  decide +kernel
def t75049 : CertTree := (.conflictDup 3 5 8 10)
theorem t75049_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,0,9,5,2] [] [] t75049 = true := by
  decide +kernel
def t75048 : CertTree := (.branch false t113940 [(2,t113941),(5,t113942),(6,t113943),(8,t113944)])
theorem t75048_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,9,0,5,2] [] [] t75048 = true := by
  dsimp only [t75048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113940_ok,t113941_ok,t113942_ok,t113943_ok,t113944_ok]
  decide +kernel
def t75047 : CertTree := (.branch false t113935 [(2,t113936),(5,t113937),(7,t113938),(8,t113939)])
theorem t75047_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,9,0,0,5,2] [] [] t75047 = true := by
  dsimp only [t75047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113935_ok,t113936_ok,t113937_ok,t113938_ok,t113939_ok]
  decide +kernel
def t75046 : CertTree := (.branch false t113930 [(2,t113931),(6,t113932),(7,t113933),(8,t113934)])
theorem t75046_ok : checkTreeNode 12 85 10 [3,1,0,6,8,9,0,0,0,5,2] [] [] t75046 = true := by
  dsimp only [t75046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113930_ok,t113931_ok,t113932_ok,t113933_ok,t113934_ok]
  decide +kernel
def t75045 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t75045_ok : checkTreeNode 12 85 10 [3,1,9,6,8,0,0,0,0,5,2] [] [] t75045 = true := by
  decide +kernel
def t75044 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t75044_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,0,0,5,2] [9] [] t75044 = true := by
  decide +kernel
def t40382 : CertTree := (.branch false t75062 [(2,t75063),(4,t75064),(5,t75065),(6,t75066),(8,t75067)])
theorem t40382_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,8,0,5,2] [] [] t40382 = true := by
  dsimp only [t40382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75062_ok,t75063_ok,t75064_ok,t75065_ok,t75066_ok,t75067_ok]
  decide +kernel
def t40381 : CertTree := (.branch false t75056 [(2,t75057),(4,t75058),(5,t75059),(7,t75060),(8,t75061)])
theorem t40381_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,8,0,0,5,2] [] [] t40381 = true := by
  dsimp only [t40381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75056_ok,t75057_ok,t75058_ok,t75059_ok,t75060_ok,t75061_ok]
  decide +kernel
def t40380 : CertTree := (.branch false t75050 [(2,t75051),(4,t75052),(6,t75053),(7,t75054),(8,t75055)])
theorem t40380_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,0,0,0,5,2] [] [] t40380 = true := by
  dsimp only [t40380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75050_ok,t75051_ok,t75052_ok,t75053_ok,t75054_ok,t75055_ok]
  decide +kernel
def t40379 : CertTree := (.branch false t75044 [(2,t75045),(5,t75046),(6,t75047),(7,t75048),(8,t75049)])
theorem t40379_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,0,0,0,5,2] [] [] t40379 = true := by
  dsimp only [t40379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75044_ok,t75045_ok,t75046_ok,t75047_ok,t75048_ok,t75049_ok]
  decide +kernel
end Pure12L85
