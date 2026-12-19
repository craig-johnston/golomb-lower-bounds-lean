import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208475 : CertTree := (.conflictDup 1 3 8 11)
theorem t208475_ok : checkTreeNode 12 85 16 [1,5,15,8,9,2,10,14,13,3,4] [] [] t208475 = true := by
  decide +kernel
def t208474 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208474_ok : checkTreeNode 12 85 16 [1,5,0,8,9,2,10,14,13,3,4] [15] [] t208474 = true := by
  decide +kernel
def t208473 : CertTree := (.conflictDup 2 6 7 11)
theorem t208473_ok : checkTreeNode 12 85 16 [1,5,8,11,10,2,0,9,15,3,4] [] [] t208473 = true := by
  decide +kernel
def t208472 : CertTree := (.conflictDup 1 4 6 8)
theorem t208472_ok : checkTreeNode 12 85 16 [1,5,8,11,10,2,15,9,0,3,4] [] [] t208472 = true := by
  decide +kernel
def t208471 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t208471_ok : checkTreeNode 12 85 16 [1,5,8,11,10,2,0,9,0,3,4] [15] [] t208471 = true := by
  decide +kernel
def t202389 : CertTree := (.conflictDup 4 7 8 11)
theorem t202389_ok : checkTreeNode 12 85 15 [1,5,0,12,11,2,8,9,14,3,4] [] [] t202389 = true := by
  decide +kernel
def t202388 : CertTree := (.conflictDup 1 3 5 8)
theorem t202388_ok : checkTreeNode 12 85 15 [1,5,14,12,11,2,8,9,0,3,4] [] [] t202388 = true := by
  decide +kernel
def t202387 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202387_ok : checkTreeNode 12 85 15 [1,5,0,12,11,2,8,9,0,3,4] [14] [] t202387 = true := by
  decide +kernel
def t202386 : CertTree := (.conflictDup 4 7 8 11)
theorem t202386_ok : checkTreeNode 12 85 15 [1,5,12,0,8,2,11,9,14,3,4] [] [] t202386 = true := by
  decide +kernel
def t202385 : CertTree := (.conflictDup 3 5 5 8)
theorem t202385_ok : checkTreeNode 12 85 15 [1,5,12,14,8,2,11,9,0,3,4] [] [] t202385 = true := by
  decide +kernel
def t202384 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202384_ok : checkTreeNode 12 85 15 [1,5,12,0,8,2,11,9,0,3,4] [14] [] t202384 = true := by
  decide +kernel
def t202383 : CertTree := (.conflictDup 4 7 8 11)
theorem t202383_ok : checkTreeNode 12 85 15 [1,5,0,9,8,2,11,12,14,3,4] [] [] t202383 = true := by
  decide +kernel
def t202382 : CertTree := (.conflictDup 2 4 6 8)
theorem t202382_ok : checkTreeNode 12 85 15 [1,5,14,9,8,2,11,12,0,3,4] [] [] t202382 = true := by
  decide +kernel
def t202381 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202381_ok : checkTreeNode 12 85 15 [1,5,0,9,8,2,11,12,0,3,4] [14] [] t202381 = true := by
  decide +kernel
def t202380 : CertTree := (.conflictDup 4 6 8 11)
theorem t202380_ok : checkTreeNode 12 85 15 [1,5,0,8,14,2,11,10,9,3,4] [] [] t202380 = true := by
  decide +kernel
def t202379 : CertTree := (.conflictDup 2 4 7 10)
theorem t202379_ok : checkTreeNode 12 85 15 [1,5,14,8,0,2,11,10,9,3,4] [] [] t202379 = true := by
  decide +kernel
def t202378 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202378_ok : checkTreeNode 12 85 15 [1,5,0,8,0,2,11,10,9,3,4] [14] [] t202378 = true := by
  decide +kernel
def t202377 : CertTree := (.conflictDup 4 7 7 10)
theorem t202377_ok : checkTreeNode 12 85 15 [1,5,0,8,14,2,9,12,10,3,4] [] [] t202377 = true := by
  decide +kernel
def t202376 : CertTree := (.conflictDup 2 4 7 9)
theorem t202376_ok : checkTreeNode 12 85 15 [1,5,14,8,0,2,9,12,10,3,4] [] [] t202376 = true := by
  decide +kernel
def t202375 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202375_ok : checkTreeNode 12 85 15 [1,5,0,8,0,2,9,12,10,3,4] [14] [] t202375 = true := by
  decide +kernel
def t202374 : CertTree := (.conflictDup 4 7 8 11)
theorem t202374_ok : checkTreeNode 12 85 15 [1,5,0,8,10,2,9,13,14,3,4] [] [] t202374 = true := by
  decide +kernel
def t202373 : CertTree := (.conflictDup 2 4 6 8)
theorem t202373_ok : checkTreeNode 12 85 15 [1,5,14,8,10,2,9,13,0,3,4] [] [] t202373 = true := by
  decide +kernel
def t202372 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202372_ok : checkTreeNode 12 85 15 [1,5,0,8,10,2,9,13,0,3,4] [14] [] t202372 = true := by
  decide +kernel
def t202371 : CertTree := (.branch false t208474 [(2,t208475)])
theorem t202371_ok : checkTreeNode 12 85 15 [1,5,0,8,9,2,10,14,13,3,4] [] [] t202371 = true := by
  dsimp only [t202371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208474_ok,t208475_ok]
  decide +kernel
def t202370 : CertTree := (.conflictDup 0 3 8 11)
theorem t202370_ok : checkTreeNode 12 85 15 [1,5,14,8,9,2,10,0,13,3,4] [] [] t202370 = true := by
  decide +kernel
def t202369 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202369_ok : checkTreeNode 12 85 15 [1,5,0,8,9,2,10,0,13,3,4] [14] [] t202369 = true := by
  decide +kernel
def t202368 : CertTree := (.conflictDup 4 7 8 11)
theorem t202368_ok : checkTreeNode 12 85 15 [1,5,0,8,9,2,10,13,14,3,4] [] [] t202368 = true := by
  decide +kernel
def t202367 : CertTree := (.conflictDup 1 3 3 6)
theorem t202367_ok : checkTreeNode 12 85 15 [1,5,14,8,9,2,10,13,0,3,4] [] [] t202367 = true := by
  decide +kernel
def t202366 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202366_ok : checkTreeNode 12 85 15 [1,5,0,8,9,2,10,13,0,3,4] [14] [] t202366 = true := by
  decide +kernel
def t202365 : CertTree := (.branch false t208471 [(6,t208472),(8,t208473)])
theorem t202365_ok : checkTreeNode 12 85 15 [1,5,8,11,10,2,0,9,0,3,4] [] [] t202365 = true := by
  dsimp only [t202365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208471_ok,t208472_ok,t208473_ok]
  decide +kernel
def t188546 : CertTree := (.branch false t202387 [(2,t202388),(8,t202389)])
theorem t188546_ok : checkTreeNode 12 85 14 [1,5,0,12,11,2,8,9,0,3,4] [] [] t188546 = true := by
  dsimp only [t188546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202387_ok,t202388_ok,t202389_ok]
  decide +kernel
def t188545 : CertTree := (.conflictDup 3 6 7 10)
theorem t188545_ok : checkTreeNode 12 85 14 [1,5,0,11,12,2,8,9,13,3,4] [] [] t188545 = true := by
  decide +kernel
def t188544 : CertTree := (.conflictDup 0 3 5 8)
theorem t188544_ok : checkTreeNode 12 85 14 [1,5,13,11,12,2,8,9,0,3,4] [] [] t188544 = true := by
  decide +kernel
def t188543 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188543_ok : checkTreeNode 12 85 14 [1,5,0,11,12,2,8,9,0,3,4] [13] [] t188543 = true := by
  decide +kernel
def t188542 : CertTree := (.conflictDup 4 7 7 9)
theorem t188542_ok : checkTreeNode 12 85 14 [1,5,0,9,13,2,8,12,11,3,4] [] [] t188542 = true := by
  decide +kernel
def t188541 : CertTree := (.conflictDup 1 3 8 11)
theorem t188541_ok : checkTreeNode 12 85 14 [1,5,13,9,0,2,8,12,11,3,4] [] [] t188541 = true := by
  decide +kernel
def t188540 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188540_ok : checkTreeNode 12 85 14 [1,5,0,9,0,2,8,12,11,3,4] [13] [] t188540 = true := by
  decide +kernel
def t188539 : CertTree := (.conflictDup 1 4 7 9)
theorem t188539_ok : checkTreeNode 12 85 14 [1,5,11,9,0,2,8,13,12,3,4] [] [] t188539 = true := by
  decide +kernel
def t188538 : CertTree := (.conflictDup 4 6 8 10)
theorem t188538_ok : checkTreeNode 12 85 14 [1,5,11,9,13,2,8,0,12,3,4] [] [] t188538 = true := by
  decide +kernel
def t188537 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188537_ok : checkTreeNode 12 85 14 [1,5,11,9,0,2,8,0,12,3,4] [13] [] t188537 = true := by
  decide +kernel
def t188536 : CertTree := (.branch false t202384 [(3,t202385),(8,t202386)])
theorem t188536_ok : checkTreeNode 12 85 14 [1,5,12,0,8,2,11,9,0,3,4] [] [] t188536 = true := by
  dsimp only [t188536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202384_ok,t202385_ok,t202386_ok]
  decide +kernel
def t188535 : CertTree := (.conflictDup 0 4 7 11)
theorem t188535_ok : checkTreeNode 12 85 14 [1,5,12,11,8,2,0,9,13,3,4] [] [] t188535 = true := by
  decide +kernel
def t188534 : CertTree := (.conflictDup 2 4 4 7)
theorem t188534_ok : checkTreeNode 12 85 14 [1,5,12,11,8,2,13,9,0,3,4] [] [] t188534 = true := by
  decide +kernel
def t188533 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188533_ok : checkTreeNode 12 85 14 [1,5,12,11,8,2,0,9,0,3,4] [13] [] t188533 = true := by
  decide +kernel
def t188532 : CertTree := (.conflictDup 5 7 8 10)
theorem t188532_ok : checkTreeNode 12 85 14 [1,5,11,0,8,2,13,9,12,3,4] [] [] t188532 = true := by
  decide +kernel
def t188531 : CertTree := (.conflictDup 2 4 7 10)
theorem t188531_ok : checkTreeNode 12 85 14 [1,5,11,13,8,2,0,9,12,3,4] [] [] t188531 = true := by
  decide +kernel
def t188530 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188530_ok : checkTreeNode 12 85 14 [1,5,11,0,8,2,0,9,12,3,4] [13] [] t188530 = true := by
  decide +kernel
def t188529 : CertTree := (.conflictDup 1 3 8 10)
theorem t188529_ok : checkTreeNode 12 85 14 [1,5,11,0,8,2,12,9,13,3,4] [] [] t188529 = true := by
  decide +kernel
def t188528 : CertTree := (.conflictDup 3 5 6 8)
theorem t188528_ok : checkTreeNode 12 85 14 [1,5,11,13,8,2,12,9,0,3,4] [] [] t188528 = true := by
  decide +kernel
def t188527 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188527_ok : checkTreeNode 12 85 14 [1,5,11,0,8,2,12,9,0,3,4] [13] [] t188527 = true := by
  decide +kernel
def t188526 : CertTree := (.conflictDup 3 5 8 11)
theorem t188526_ok : checkTreeNode 12 85 14 [1,5,11,12,8,2,0,9,13,3,4] [] [] t188526 = true := by
  decide +kernel
def t188525 : CertTree := (.conflictDup 3 6 6 8)
theorem t188525_ok : checkTreeNode 12 85 14 [1,5,11,12,8,2,13,9,0,3,4] [] [] t188525 = true := by
  decide +kernel
def t188524 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188524_ok : checkTreeNode 12 85 14 [1,5,11,12,8,2,0,9,0,3,4] [13] [] t188524 = true := by
  decide +kernel
def t188523 : CertTree := (.conflictDup 4 7 7 9)
theorem t188523_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,13,12,11,3,4] [] [] t188523 = true := by
  decide +kernel
def t188522 : CertTree := (.conflictDup 1 3 8 11)
theorem t188522_ok : checkTreeNode 12 85 14 [1,5,13,9,8,2,0,12,11,3,4] [] [] t188522 = true := by
  decide +kernel
def t188521 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188521_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,0,12,11,3,4] [13] [] t188521 = true := by
  decide +kernel
def t188520 : CertTree := (.conflictDup 3 7 7 11)
theorem t188520_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,12,11,13,3,4] [] [] t188520 = true := by
  decide +kernel
def t188519 : CertTree := (.conflictDup 2 4 4 7)
theorem t188519_ok : checkTreeNode 12 85 14 [1,5,13,9,8,2,12,11,0,3,4] [] [] t188519 = true := by
  decide +kernel
def t188518 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188518_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,12,11,0,3,4] [13] [] t188518 = true := by
  decide +kernel
def t188517 : CertTree := (.branch false t202381 [(2,t202382),(8,t202383)])
theorem t188517_ok : checkTreeNode 12 85 14 [1,5,0,9,8,2,11,12,0,3,4] [] [] t188517 = true := by
  dsimp only [t188517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202381_ok,t202382_ok,t202383_ok]
  decide +kernel
def t188516 : CertTree := (.branch false t202378 [(2,t202379),(4,t202380)])
theorem t188516_ok : checkTreeNode 12 85 14 [1,5,0,8,0,2,11,10,9,3,4] [] [] t188516 = true := by
  dsimp only [t188516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202378_ok,t202379_ok,t202380_ok]
  decide +kernel
def t188515 : CertTree := (.conflictDup 3 6 7 10)
theorem t188515_ok : checkTreeNode 12 85 14 [1,5,0,8,13,2,10,9,11,3,4] [] [] t188515 = true := by
  decide +kernel
def t188514 : CertTree := (.conflictDup 1 3 8 11)
theorem t188514_ok : checkTreeNode 12 85 14 [1,5,13,8,0,2,10,9,11,3,4] [] [] t188514 = true := by
  decide +kernel
def t188513 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188513_ok : checkTreeNode 12 85 14 [1,5,0,8,0,2,10,9,11,3,4] [13] [] t188513 = true := by
  decide +kernel
def t188512 : CertTree := (.conflictDup 3 6 8 11)
theorem t188512_ok : checkTreeNode 12 85 14 [1,5,11,8,10,2,0,9,13,3,4] [] [] t188512 = true := by
  decide +kernel
def t188511 : CertTree := (.conflictDup 1 4 5 8)
theorem t188511_ok : checkTreeNode 12 85 14 [1,5,11,8,10,2,13,9,0,3,4] [] [] t188511 = true := by
  decide +kernel
def t188510 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188510_ok : checkTreeNode 12 85 14 [1,5,11,8,10,2,0,9,0,3,4] [13] [] t188510 = true := by
  decide +kernel
def t188509 : CertTree := (.branch false t202375 [(2,t202376),(4,t202377)])
theorem t188509_ok : checkTreeNode 12 85 14 [1,5,0,8,0,2,9,12,10,3,4] [] [] t188509 = true := by
  dsimp only [t188509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202375_ok,t202376_ok,t202377_ok]
  decide +kernel
def t188508 : CertTree := (.conflictDup 3 5 8 11)
theorem t188508_ok : checkTreeNode 12 85 14 [1,5,0,8,12,2,9,10,13,3,4] [] [] t188508 = true := by
  decide +kernel
def t188507 : CertTree := (.conflictDup 0 3 6 8)
theorem t188507_ok : checkTreeNode 12 85 14 [1,5,13,8,12,2,9,10,0,3,4] [] [] t188507 = true := by
  decide +kernel
def t188506 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188506_ok : checkTreeNode 12 85 14 [1,5,0,8,12,2,9,10,0,3,4] [13] [] t188506 = true := by
  decide +kernel
def t188505 : CertTree := (.conflictDup 2 4 8 11)
theorem t188505_ok : checkTreeNode 12 85 14 [1,5,12,8,0,2,9,10,13,3,4] [] [] t188505 = true := by
  decide +kernel
def t188504 : CertTree := (.conflictDup 3 5 5 8)
theorem t188504_ok : checkTreeNode 12 85 14 [1,5,12,8,13,2,9,10,0,3,4] [] [] t188504 = true := by
  decide +kernel
def t188503 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t188503_ok : checkTreeNode 12 85 14 [1,5,12,8,0,2,9,10,0,3,4] [13] [] t188503 = true := by
  decide +kernel
def t188502 : CertTree := (.conflictDup 3 6 8 11)
theorem t188502_ok : checkTreeNode 12 85 14 [1,5,0,8,10,2,9,0,13,3,4] [] [] t188502 = true := by
  decide +kernel
def t188501 : CertTree := (.branch false t202372 [(2,t202373),(8,t202374)])
theorem t188501_ok : checkTreeNode 12 85 14 [1,5,0,8,10,2,9,13,0,3,4] [] [] t188501 = true := by
  dsimp only [t188501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202372_ok,t202373_ok,t202374_ok]
  decide +kernel
def t188500 : CertTree := (.conflictDup 2 4 4 7)
theorem t188500_ok : checkTreeNode 12 85 14 [1,5,13,8,10,2,9,0,0,3,4] [] [] t188500 = true := by
  decide +kernel
def t188499 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t188499_ok : checkTreeNode 12 85 14 [1,5,0,8,10,2,9,0,0,3,4] [13] [] t188499 = true := by
  decide +kernel
def t188498 : CertTree := (.conflictDup 4 7 7 9)
theorem t188498_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,12,10,13,3,4] [] [] t188498 = true := by
  decide +kernel
def t188497 : CertTree := (.conflictDup 0 3 3 6)
theorem t188497_ok : checkTreeNode 12 85 14 [1,5,13,8,9,2,12,10,0,3,4] [] [] t188497 = true := by
  decide +kernel
def t188496 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188496_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,12,10,0,3,4] [13] [] t188496 = true := by
  decide +kernel
def t188495 : CertTree := (.branch false t202369 [(2,t202370),(7,t202371)])
theorem t188495_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,10,0,13,3,4] [] [] t188495 = true := by
  dsimp only [t188495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202369_ok,t202370_ok,t202371_ok]
  decide +kernel
def t188494 : CertTree := (.branch false t202366 [(2,t202367),(8,t202368)])
theorem t188494_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,10,13,0,3,4] [] [] t188494 = true := by
  dsimp only [t188494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202366_ok,t202367_ok,t202368_ok]
  decide +kernel
def t188493 : CertTree := (.conflictDup 2 4 4 7)
theorem t188493_ok : checkTreeNode 12 85 14 [1,5,13,8,9,2,10,0,0,3,4] [] [] t188493 = true := by
  decide +kernel
def t188492 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t188492_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,10,0,0,3,4] [13] [] t188492 = true := by
  decide +kernel
def t188491 : CertTree := (.advance 0 3 t202365)
theorem t188491_ok : checkTreeNode 12 85 14 [1,5,8,11,10,2,0,9,0,3,4] [] [] t188491 = true := by
  dsimp only [t188491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202365_ok]
  decide +kernel
def t161633 : CertTree := (.conflictDup 5 8 8 11)
theorem t161633_ok : checkTreeNode 12 85 13 [1,5,0,0,11,2,8,9,12,3,4] [] [] t161633 = true := by
  decide +kernel
def t161632 : CertTree := (.advance 4 6 t188546)
theorem t161632_ok : checkTreeNode 12 85 13 [1,5,0,12,11,2,8,9,0,3,4] [] [] t161632 = true := by
  dsimp only [t161632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188546_ok]
  decide +kernel
def t161631 : CertTree := (.conflictDup 1 3 6 8)
theorem t161631_ok : checkTreeNode 12 85 13 [1,5,12,0,11,2,8,9,0,3,4] [] [] t161631 = true := by
  decide +kernel
def t161630 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161630_ok : checkTreeNode 12 85 13 [1,5,0,0,11,2,8,9,0,3,4] [12] [] t161630 = true := by
  decide +kernel
def t161629 : CertTree := (.conflictDup 5 8 8 11)
theorem t161629_ok : checkTreeNode 12 85 13 [1,5,0,11,0,2,8,9,12,3,4] [] [] t161629 = true := by
  decide +kernel
def t161628 : CertTree := (.branch false t188543 [(2,t188544),(8,t188545)])
theorem t161628_ok : checkTreeNode 12 85 13 [1,5,0,11,12,2,8,9,0,3,4] [] [] t161628 = true := by
  dsimp only [t161628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188543_ok,t188544_ok,t188545_ok]
  decide +kernel
def t161627 : CertTree := (.conflictDup 1 3 6 8)
theorem t161627_ok : checkTreeNode 12 85 13 [1,5,12,11,0,2,8,9,0,3,4] [] [] t161627 = true := by
  decide +kernel
def t161626 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161626_ok : checkTreeNode 12 85 13 [1,5,0,11,0,2,8,9,0,3,4] [12] [] t161626 = true := by
  decide +kernel
def t161625 : CertTree := (.branch false t188540 [(2,t188541),(4,t188542)])
theorem t161625_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,8,12,11,3,4] [] [] t161625 = true := by
  dsimp only [t161625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188540_ok,t188541_ok,t188542_ok]
  decide +kernel
def t161624 : CertTree := (.conflictDup 4 6 8 10)
theorem t161624_ok : checkTreeNode 12 85 13 [1,5,0,9,12,2,8,0,11,3,4] [] [] t161624 = true := by
  decide +kernel
def t161623 : CertTree := (.conflictDup 0 3 8 11)
theorem t161623_ok : checkTreeNode 12 85 13 [1,5,12,9,0,2,8,0,11,3,4] [] [] t161623 = true := by
  decide +kernel
def t161622 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161622_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,8,0,11,3,4] [12] [] t161622 = true := by
  decide +kernel
def t161621 : CertTree := (.conflictDup 6 8 8 11)
theorem t161621_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,8,11,12,3,4] [] [] t161621 = true := by
  decide +kernel
def t161620 : CertTree := (.conflictDup 3 5 5 8)
theorem t161620_ok : checkTreeNode 12 85 13 [1,5,0,9,12,2,8,11,0,3,4] [] [] t161620 = true := by
  decide +kernel
def t161619 : CertTree := (.conflictDup 2 4 5 8)
theorem t161619_ok : checkTreeNode 12 85 13 [1,5,12,9,0,2,8,11,0,3,4] [] [] t161619 = true := by
  decide +kernel
def t161618 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161618_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,8,11,0,3,4] [12] [] t161618 = true := by
  decide +kernel
def t161617 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t161617_ok : checkTreeNode 12 85 13 [1,5,0,9,11,2,8,0,12,3,4] [] [] t161617 = true := by
  decide +kernel
def t161616 : CertTree := (.conflictDup 3 5 6 8)
theorem t161616_ok : checkTreeNode 12 85 13 [1,5,0,9,11,2,8,12,0,3,4] [] [] t161616 = true := by
  decide +kernel
def t161615 : CertTree := (.conflictDup 2 4 4 7)
theorem t161615_ok : checkTreeNode 12 85 13 [1,5,12,9,11,2,8,0,0,3,4] [] [] t161615 = true := by
  decide +kernel
def t161614 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t161614_ok : checkTreeNode 12 85 13 [1,5,0,9,11,2,8,0,0,3,4] [12] [] t161614 = true := by
  decide +kernel
def t161613 : CertTree := (.branch false t188537 [(4,t188538),(7,t188539)])
theorem t161613_ok : checkTreeNode 12 85 13 [1,5,11,9,0,2,8,0,12,3,4] [] [] t161613 = true := by
  dsimp only [t161613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188537_ok,t188538_ok,t188539_ok]
  decide +kernel
def t161612 : CertTree := (.conflictDup 2 4 6 8)
theorem t161612_ok : checkTreeNode 12 85 13 [1,5,11,9,0,2,8,12,0,3,4] [] [] t161612 = true := by
  decide +kernel
def t161611 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t161611_ok : checkTreeNode 12 85 13 [1,5,11,9,12,2,8,0,0,3,4] [] [] t161611 = true := by
  decide +kernel
def t161610 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t161610_ok : checkTreeNode 12 85 13 [1,5,11,9,0,2,8,0,0,3,4] [12] [] t161610 = true := by
  decide +kernel
def t161609 : CertTree := (.conflictDup 5 7 8 10)
theorem t161609_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,12,9,11,3,4] [] [] t161609 = true := by
  decide +kernel
def t161608 : CertTree := (.conflictDup 3 5 7 9)
theorem t161608_ok : checkTreeNode 12 85 13 [1,5,0,12,8,2,0,9,11,3,4] [] [] t161608 = true := by
  decide +kernel
def t161607 : CertTree := (.conflictDup 0 3 8 11)
theorem t161607_ok : checkTreeNode 12 85 13 [1,5,12,0,8,2,0,9,11,3,4] [] [] t161607 = true := by
  decide +kernel
def t161606 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161606_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,0,9,11,3,4] [12] [] t161606 = true := by
  decide +kernel
def t161605 : CertTree := (.conflictDup 4 7 7 9)
theorem t161605_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,11,9,12,3,4] [] [] t161605 = true := by
  decide +kernel
def t161604 : CertTree := (.conflictDup 3 5 6 8)
theorem t161604_ok : checkTreeNode 12 85 13 [1,5,0,12,8,2,11,9,0,3,4] [] [] t161604 = true := by
  decide +kernel
def t161603 : CertTree := (.advance 5 7 t188536)
theorem t161603_ok : checkTreeNode 12 85 13 [1,5,12,0,8,2,11,9,0,3,4] [] [] t161603 = true := by
  dsimp only [t161603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188536_ok]
  decide +kernel
def t161602 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161602_ok : checkTreeNode 12 85 13 [1,5,0,0,8,2,11,9,0,3,4] [12] [] t161602 = true := by
  decide +kernel
def t161601 : CertTree := (.conflictDup 3 5 8 11)
theorem t161601_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,0,9,12,3,4] [] [] t161601 = true := by
  decide +kernel
def t161600 : CertTree := (.conflictDup 3 6 6 8)
theorem t161600_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,12,9,0,3,4] [] [] t161600 = true := by
  decide +kernel
def t161599 : CertTree := (.branch false t188533 [(6,t188534),(8,t188535)])
theorem t161599_ok : checkTreeNode 12 85 13 [1,5,12,11,8,2,0,9,0,3,4] [] [] t161599 = true := by
  dsimp only [t161599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188533_ok,t188534_ok,t188535_ok]
  decide +kernel
def t161598 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161598_ok : checkTreeNode 12 85 13 [1,5,0,11,8,2,0,9,0,3,4] [12] [] t161598 = true := by
  decide +kernel
def t161597 : CertTree := (.branch false t188530 [(3,t188531),(6,t188532)])
theorem t161597_ok : checkTreeNode 12 85 13 [1,5,11,0,8,2,0,9,12,3,4] [] [] t161597 = true := by
  dsimp only [t161597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188530_ok,t188531_ok,t188532_ok]
  decide +kernel
def t161596 : CertTree := (.branch false t188527 [(3,t188528),(8,t188529)])
theorem t161596_ok : checkTreeNode 12 85 13 [1,5,11,0,8,2,12,9,0,3,4] [] [] t161596 = true := by
  dsimp only [t161596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188527_ok,t188528_ok,t188529_ok]
  decide +kernel
def t161595 : CertTree := (.branch false t188524 [(6,t188525),(8,t188526)])
theorem t161595_ok : checkTreeNode 12 85 13 [1,5,11,12,8,2,0,9,0,3,4] [] [] t161595 = true := by
  dsimp only [t161595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188524_ok,t188525_ok,t188526_ok]
  decide +kernel
def t161594 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161594_ok : checkTreeNode 12 85 13 [1,5,11,0,8,2,0,9,0,3,4] [12] [] t161594 = true := by
  decide +kernel
def t161593 : CertTree := (.branch false t188521 [(2,t188522),(6,t188523)])
theorem t161593_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,12,11,3,4] [] [] t161593 = true := by
  dsimp only [t161593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188521_ok,t188522_ok,t188523_ok]
  decide +kernel
def t161592 : CertTree := (.conflictDup 5 7 8 10)
theorem t161592_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,12,0,11,3,4] [] [] t161592 = true := by
  decide +kernel
def t161591 : CertTree := (.conflictDup 0 3 8 11)
theorem t161591_ok : checkTreeNode 12 85 13 [1,5,12,9,8,2,0,0,11,3,4] [] [] t161591 = true := by
  decide +kernel
def t161590 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t161590_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,0,11,3,4] [12] [] t161590 = true := by
  decide +kernel
def t161589 : CertTree := (.conflictDup 3 6 8 11)
theorem t161589_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,11,12,3,4] [] [] t161589 = true := by
  decide +kernel
def t161588 : CertTree := (.branch false t188518 [(2,t188519),(8,t188520)])
theorem t161588_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,12,11,0,3,4] [] [] t161588 = true := by
  dsimp only [t161588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188518_ok,t188519_ok,t188520_ok]
  decide +kernel
def t161587 : CertTree := (.conflictDup 1 3 3 5)
theorem t161587_ok : checkTreeNode 12 85 13 [1,5,12,9,8,2,0,11,0,3,4] [] [] t161587 = true := by
  decide +kernel
def t161586 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161586_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,0,11,0,3,4] [12] [] t161586 = true := by
  decide +kernel
def t161585 : CertTree := (.conflictDup 3 6 8 11)
theorem t161585_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,11,0,12,3,4] [] [] t161585 = true := by
  decide +kernel
def t161584 : CertTree := (.advance 5 7 t188517)
theorem t161584_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,11,12,0,3,4] [] [] t161584 = true := by
  dsimp only [t161584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188517_ok]
  decide +kernel
def t161583 : CertTree := (.conflictDup 2 4 4 7)
theorem t161583_ok : checkTreeNode 12 85 13 [1,5,12,9,8,2,11,0,0,3,4] [] [] t161583 = true := by
  decide +kernel
def t161582 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t161582_ok : checkTreeNode 12 85 13 [1,5,0,9,8,2,11,0,0,3,4] [12] [] t161582 = true := by
  decide +kernel
def t161581 : CertTree := (.advance 5 7 t188516)
theorem t161581_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,11,10,9,3,4] [] [] t161581 = true := by
  dsimp only [t161581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188516_ok]
  decide +kernel
def t161580 : CertTree := (.branch false t188513 [(2,t188514),(4,t188515)])
theorem t161580_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,10,9,11,3,4] [] [] t161580 = true := by
  dsimp only [t161580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188513_ok,t188514_ok,t188515_ok]
  decide +kernel
def t161579 : CertTree := (.branch false t188510 [(6,t188511),(8,t188512)])
theorem t161579_ok : checkTreeNode 12 85 13 [1,5,11,8,10,2,0,9,0,3,4] [] [] t161579 = true := by
  dsimp only [t161579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188510_ok,t188511_ok,t188512_ok]
  decide +kernel
def t161578 : CertTree := (.conflictDup 1 3 8 10)
theorem t161578_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,11,9,12,3,4] [] [] t161578 = true := by
  decide +kernel
def t161577 : CertTree := (.conflictDup 3 5 6 8)
theorem t161577_ok : checkTreeNode 12 85 13 [1,5,10,8,12,2,11,9,0,3,4] [] [] t161577 = true := by
  decide +kernel
def t161576 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t161576_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,11,9,0,3,4] [12] [] t161576 = true := by
  decide +kernel
def t161575 : CertTree := (.conflictDup 3 5 8 11)
theorem t161575_ok : checkTreeNode 12 85 13 [1,5,10,8,11,2,0,9,12,3,4] [] [] t161575 = true := by
  decide +kernel
def t161574 : CertTree := (.conflictDup 3 6 6 8)
theorem t161574_ok : checkTreeNode 12 85 13 [1,5,10,8,11,2,12,9,0,3,4] [] [] t161574 = true := by
  decide +kernel
def t161573 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161573_ok : checkTreeNode 12 85 13 [1,5,10,8,11,2,0,9,0,3,4] [12] [] t161573 = true := by
  decide +kernel
def t161572 : CertTree := (.advance 8 10 t188509)
theorem t161572_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,12,10,3,4] [] [] t161572 = true := by
  dsimp only [t161572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188509_ok]
  decide +kernel
def t161571 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t161571_ok : checkTreeNode 12 85 13 [1,5,0,8,12,2,9,0,10,3,4] [] [] t161571 = true := by
  decide +kernel
def t161570 : CertTree := (.conflictDup 1 3 8 11)
theorem t161570_ok : checkTreeNode 12 85 13 [1,5,12,8,0,2,9,0,10,3,4] [] [] t161570 = true := by
  decide +kernel
def t161569 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161569_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,0,10,3,4] [12] [] t161569 = true := by
  decide +kernel
def t161568 : CertTree := (.conflictDup 6 8 8 11)
theorem t161568_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,10,12,3,4] [] [] t161568 = true := by
  decide +kernel
def t161567 : CertTree := (.branch false t188506 [(2,t188507),(8,t188508)])
theorem t161567_ok : checkTreeNode 12 85 13 [1,5,0,8,12,2,9,10,0,3,4] [] [] t161567 = true := by
  dsimp only [t161567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188506_ok,t188507_ok,t188508_ok]
  decide +kernel
def t161566 : CertTree := (.branch false t188503 [(4,t188504),(8,t188505)])
theorem t161566_ok : checkTreeNode 12 85 13 [1,5,12,8,0,2,9,10,0,3,4] [] [] t161566 = true := by
  dsimp only [t161566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188503_ok,t188504_ok,t188505_ok]
  decide +kernel
def t161565 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161565_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,10,0,3,4] [12] [] t161565 = true := by
  decide +kernel
def t161564 : CertTree := (.branch false t188499 [(2,t188500),(7,t188501),(8,t188502)])
theorem t161564_ok : checkTreeNode 12 85 13 [1,5,0,8,10,2,9,0,0,3,4] [] [] t161564 = true := by
  dsimp only [t161564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188499_ok,t188500_ok,t188501_ok,t188502_ok]
  decide +kernel
def t161563 : CertTree := (.conflictDup 1 3 8 10)
theorem t161563_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,9,0,12,3,4] [] [] t161563 = true := by
  decide +kernel
def t161562 : CertTree := (.conflictDup 1 4 5 8)
theorem t161562_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,9,12,0,3,4] [] [] t161562 = true := by
  decide +kernel
def t161561 : CertTree := (.conflictDup 1 4 4 7)
theorem t161561_ok : checkTreeNode 12 85 13 [1,5,10,8,12,2,9,0,0,3,4] [] [] t161561 = true := by
  decide +kernel
def t161560 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t161560_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,9,0,0,3,4] [12] [] t161560 = true := by
  decide +kernel
def t161559 : CertTree := (.conflictDup 3 6 8 11)
theorem t161559_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,0,10,12,3,4] [] [] t161559 = true := by
  decide +kernel
def t161558 : CertTree := (.branch false t188496 [(2,t188497),(8,t188498)])
theorem t161558_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,12,10,0,3,4] [] [] t161558 = true := by
  dsimp only [t161558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188496_ok,t188497_ok,t188498_ok]
  decide +kernel
def t161557 : CertTree := (.conflictDup 1 3 3 5)
theorem t161557_ok : checkTreeNode 12 85 13 [1,5,12,8,9,2,0,10,0,3,4] [] [] t161557 = true := by
  decide +kernel
def t161556 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161556_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,0,10,0,3,4] [12] [] t161556 = true := by
  decide +kernel
def t161555 : CertTree := (.branch false t188492 [(2,t188493),(7,t188494),(8,t188495)])
theorem t161555_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,10,0,0,3,4] [] [] t161555 = true := by
  dsimp only [t161555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188492_ok,t188493_ok,t188494_ok,t188495_ok]
  decide +kernel
def t161554 : CertTree := (.advance 1 3 t188491)
theorem t161554_ok : checkTreeNode 12 85 13 [1,5,8,11,10,2,0,9,0,3,4] [] [] t161554 = true := by
  dsimp only [t161554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188491_ok]
  decide +kernel
def t123453 : CertTree := (.dual 10000 [(741,p 0x44f24418820c2),(740,p 0x3cd24418820c2),(371,p 0x3c91c318818c2)] [])
theorem t123453_ok : checkTreeNode 12 85 12 [1,5,0,0,0,2,8,9,11,3,4] [] [] t123453 = true := by
  decide +kernel
def t123452 : CertTree := (.branch false t161630 [(2,t161631),(3,t161632),(8,t161633)])
theorem t123452_ok : checkTreeNode 12 85 12 [1,5,0,0,11,2,8,9,0,3,4] [] [] t123452 = true := by
  dsimp only [t123452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161630_ok,t161631_ok,t161632_ok,t161633_ok]
  decide +kernel
def t123451 : CertTree := (.branch false t161626 [(2,t161627),(4,t161628),(8,t161629)])
theorem t123451_ok : checkTreeNode 12 85 12 [1,5,0,11,0,2,8,9,0,3,4] [] [] t123451 = true := by
  dsimp only [t123451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161626_ok,t161627_ok,t161628_ok,t161629_ok]
  decide +kernel
def t123450 : CertTree := (.conflictDup 0 3 6 8)
theorem t123450_ok : checkTreeNode 12 85 12 [1,5,11,0,0,2,8,9,0,3,4] [] [] t123450 = true := by
  decide +kernel
def t123449 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t123449_ok : checkTreeNode 12 85 12 [1,5,0,0,0,2,8,9,0,3,4] [11] [] t123449 = true := by
  decide +kernel
def t123448 : CertTree := (.branch false t161622 [(2,t161623),(4,t161624),(7,t161625)])
theorem t123448_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,8,0,11,3,4] [] [] t123448 = true := by
  dsimp only [t123448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161622_ok,t161623_ok,t161624_ok,t161625_ok]
  decide +kernel
def t123447 : CertTree := (.branch false t161618 [(2,t161619),(4,t161620),(8,t161621)])
theorem t123447_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,8,11,0,3,4] [] [] t123447 = true := by
  dsimp only [t123447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161618_ok,t161619_ok,t161620_ok,t161621_ok]
  decide +kernel
def t123446 : CertTree := (.branch false t161614 [(2,t161615),(7,t161616),(8,t161617)])
theorem t123446_ok : checkTreeNode 12 85 12 [1,5,0,9,11,2,8,0,0,3,4] [] [] t123446 = true := by
  dsimp only [t123446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161614_ok,t161615_ok,t161616_ok,t161617_ok]
  decide +kernel
def t123445 : CertTree := (.branch false t161610 [(4,t161611),(7,t161612),(8,t161613)])
theorem t123445_ok : checkTreeNode 12 85 12 [1,5,11,9,0,2,8,0,0,3,4] [] [] t123445 = true := by
  dsimp only [t123445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161610_ok,t161611_ok,t161612_ok,t161613_ok]
  decide +kernel
def t123444 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123444_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,8,0,0,3,4] [11] [] t123444 = true := by
  decide +kernel
def t123443 : CertTree := (.branch false t161606 [(2,t161607),(3,t161608),(6,t161609)])
theorem t123443_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,0,9,11,3,4] [] [] t123443 = true := by
  dsimp only [t123443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161606_ok,t161607_ok,t161608_ok,t161609_ok]
  decide +kernel
def t123442 : CertTree := (.branch false t161602 [(2,t161603),(3,t161604),(8,t161605)])
theorem t123442_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,11,9,0,3,4] [] [] t123442 = true := by
  dsimp only [t123442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161602_ok,t161603_ok,t161604_ok,t161605_ok]
  decide +kernel
def t123441 : CertTree := (.branch false t161598 [(2,t161599),(6,t161600),(8,t161601)])
theorem t123441_ok : checkTreeNode 12 85 12 [1,5,0,11,8,2,0,9,0,3,4] [] [] t123441 = true := by
  dsimp only [t123441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161598_ok,t161599_ok,t161600_ok,t161601_ok]
  decide +kernel
def t123440 : CertTree := (.branch false t161594 [(3,t161595),(6,t161596),(8,t161597)])
theorem t123440_ok : checkTreeNode 12 85 12 [1,5,11,0,8,2,0,9,0,3,4] [] [] t123440 = true := by
  dsimp only [t123440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161594_ok,t161595_ok,t161596_ok,t161597_ok]
  decide +kernel
def t123439 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123439_ok : checkTreeNode 12 85 12 [1,5,0,0,8,2,0,9,0,3,4] [11] [] t123439 = true := by
  decide +kernel
def t123438 : CertTree := (.branch false t161590 [(2,t161591),(6,t161592),(7,t161593)])
theorem t123438_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,0,0,11,3,4] [] [] t123438 = true := by
  dsimp only [t123438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161590_ok,t161591_ok,t161592_ok,t161593_ok]
  decide +kernel
def t123437 : CertTree := (.branch false t161586 [(2,t161587),(6,t161588),(8,t161589)])
theorem t123437_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,0,11,0,3,4] [] [] t123437 = true := by
  dsimp only [t123437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161586_ok,t161587_ok,t161588_ok,t161589_ok]
  decide +kernel
def t123436 : CertTree := (.branch false t161582 [(2,t161583),(7,t161584),(8,t161585)])
theorem t123436_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,11,0,0,3,4] [] [] t123436 = true := by
  dsimp only [t123436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161582_ok,t161583_ok,t161584_ok,t161585_ok]
  decide +kernel
def t123435 : CertTree := (.conflictDup 0 3 3 5)
theorem t123435_ok : checkTreeNode 12 85 12 [1,5,11,9,8,2,0,0,0,3,4] [] [] t123435 = true := by
  decide +kernel
def t123434 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t123434_ok : checkTreeNode 12 85 12 [1,5,0,9,8,2,0,0,0,3,4] [11] [] t123434 = true := by
  decide +kernel
def t123433 : CertTree := (.advance 8 10 t161581)
theorem t123433_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,11,10,9,3,4] [] [] t123433 = true := by
  dsimp only [t123433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161581_ok]
  decide +kernel
def t123432 : CertTree := (.conflictDup 3 5 7 9)
theorem t123432_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,0,10,9,3,4] [] [] t123432 = true := by
  decide +kernel
def t123431 : CertTree := (.conflictDup 1 3 8 11)
theorem t123431_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,0,10,9,3,4] [] [] t123431 = true := by
  decide +kernel
def t123430 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123430_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,0,10,9,3,4] [11] [] t123430 = true := by
  decide +kernel
def t123429 : CertTree := (.conflictDup 5 7 8 10)
theorem t123429_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,11,9,10,3,4] [] [] t123429 = true := by
  decide +kernel
def t123428 : CertTree := (.conflictDup 4 6 8 10)
theorem t123428_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,0,9,10,3,4] [] [] t123428 = true := by
  decide +kernel
def t123427 : CertTree := (.conflictDup 0 3 8 11)
theorem t123427_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,0,9,10,3,4] [] [] t123427 = true := by
  decide +kernel
def t123426 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123426_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,0,9,10,3,4] [11] [] t123426 = true := by
  decide +kernel
def t123425 : CertTree := (.advance 5 7 t161580)
theorem t123425_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,10,9,11,3,4] [] [] t123425 = true := by
  dsimp only [t123425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161580_ok]
  decide +kernel
def t123424 : CertTree := (.conflictDup 3 5 6 8)
theorem t123424_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,10,9,0,3,4] [] [] t123424 = true := by
  decide +kernel
def t123423 : CertTree := (.conflictDup 2 4 6 8)
theorem t123423_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,10,9,0,3,4] [] [] t123423 = true := by
  decide +kernel
def t123422 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123422_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,10,9,0,3,4] [11] [] t123422 = true := by
  decide +kernel
def t123421 : CertTree := (.conflictDup 3 5 8 11)
theorem t123421_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,0,9,11,3,4] [] [] t123421 = true := by
  decide +kernel
def t123420 : CertTree := (.conflictDup 3 6 6 8)
theorem t123420_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,11,9,0,3,4] [] [] t123420 = true := by
  decide +kernel
def t123419 : CertTree := (.advance 4 6 t161579)
theorem t123419_ok : checkTreeNode 12 85 12 [1,5,11,8,10,2,0,9,0,3,4] [] [] t123419 = true := by
  dsimp only [t123419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161579_ok]
  decide +kernel
def t123418 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123418_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,0,9,0,3,4] [11] [] t123418 = true := by
  decide +kernel
def t123417 : CertTree := (.conflictDup 2 4 8 11)
theorem t123417_ok : checkTreeNode 12 85 12 [1,5,10,8,0,2,0,9,11,3,4] [] [] t123417 = true := by
  decide +kernel
def t123416 : CertTree := (.branch false t161576 [(4,t161577),(8,t161578)])
theorem t123416_ok : checkTreeNode 12 85 12 [1,5,10,8,0,2,11,9,0,3,4] [] [] t123416 = true := by
  dsimp only [t123416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161576_ok,t161577_ok,t161578_ok]
  decide +kernel
def t123415 : CertTree := (.branch false t161573 [(6,t161574),(8,t161575)])
theorem t123415_ok : checkTreeNode 12 85 12 [1,5,10,8,11,2,0,9,0,3,4] [] [] t123415 = true := by
  dsimp only [t123415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161573_ok,t161574_ok,t161575_ok]
  decide +kernel
def t123414 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123414_ok : checkTreeNode 12 85 12 [1,5,10,8,0,2,0,9,0,3,4] [11] [] t123414 = true := by
  decide +kernel
def t123413 : CertTree := (.branch false t161569 [(2,t161570),(4,t161571),(7,t161572)])
theorem t123413_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,9,0,10,3,4] [] [] t123413 = true := by
  dsimp only [t123413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161569_ok,t161570_ok,t161571_ok,t161572_ok]
  decide +kernel
def t123412 : CertTree := (.branch false t161565 [(2,t161566),(4,t161567),(8,t161568)])
theorem t123412_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,9,10,0,3,4] [] [] t123412 = true := by
  dsimp only [t123412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161565_ok,t161566_ok,t161567_ok,t161568_ok]
  decide +kernel
def t123411 : CertTree := (.advance 4 6 t161564)
theorem t123411_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,9,0,0,3,4] [] [] t123411 = true := by
  dsimp only [t123411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161564_ok]
  decide +kernel
def t123410 : CertTree := (.branch false t161560 [(4,t161561),(7,t161562),(8,t161563)])
theorem t123410_ok : checkTreeNode 12 85 12 [1,5,10,8,0,2,9,0,0,3,4] [] [] t123410 = true := by
  dsimp only [t123410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161560_ok,t161561_ok,t161562_ok,t161563_ok]
  decide +kernel
def t123409 : CertTree := (.branch false t161556 [(2,t161557),(6,t161558),(8,t161559)])
theorem t123409_ok : checkTreeNode 12 85 12 [1,5,0,8,9,2,0,10,0,3,4] [] [] t123409 = true := by
  dsimp only [t123409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161556_ok,t161557_ok,t161558_ok,t161559_ok]
  decide +kernel
def t123408 : CertTree := (.advance 5 7 t161555)
theorem t123408_ok : checkTreeNode 12 85 12 [1,5,0,8,9,2,10,0,0,3,4] [] [] t123408 = true := by
  dsimp only [t123408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161555_ok]
  decide +kernel
def t123407 : CertTree := (.conflictDup 1 3 8 10)
theorem t123407_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,0,10,11,3,4] [] [] t123407 = true := by
  decide +kernel
def t123406 : CertTree := (.conflictDup 0 4 5 8)
theorem t123406_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,11,10,0,3,4] [] [] t123406 = true := by
  decide +kernel
def t123405 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t123405_ok : checkTreeNode 12 85 12 [1,5,9,8,11,2,0,10,0,3,4] [] [] t123405 = true := by
  decide +kernel
def t123404 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123404_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,0,10,0,3,4] [11] [] t123404 = true := by
  decide +kernel
def t123403 : CertTree := (.conflictDup 1 3 8 10)
theorem t123403_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,10,0,11,3,4] [] [] t123403 = true := by
  decide +kernel
def t123402 : CertTree := (.conflictDup 0 4 5 8)
theorem t123402_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,10,11,0,3,4] [] [] t123402 = true := by
  decide +kernel
def t123401 : CertTree := (.conflictDup 0 4 4 7)
theorem t123401_ok : checkTreeNode 12 85 12 [1,5,9,8,11,2,10,0,0,3,4] [] [] t123401 = true := by
  decide +kernel
def t123400 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t123400_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,10,0,0,3,4] [11] [] t123400 = true := by
  decide +kernel
def t123399 : CertTree := (.conflictDup 0 3 8 10)
theorem t123399_ok : checkTreeNode 12 85 12 [1,5,8,0,0,2,10,9,11,3,4] [] [] t123399 = true := by
  decide +kernel
def t123398 : CertTree := (.conflictDup 1 3 4 6)
theorem t123398_ok : checkTreeNode 12 85 12 [1,5,8,0,11,2,10,9,0,3,4] [] [] t123398 = true := by
  decide +kernel
def t123397 : CertTree := (.conflictDup 2 4 6 8)
theorem t123397_ok : checkTreeNode 12 85 12 [1,5,8,11,0,2,10,9,0,3,4] [] [] t123397 = true := by
  decide +kernel
def t123396 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t123396_ok : checkTreeNode 12 85 12 [1,5,8,0,0,2,10,9,0,3,4] [11] [] t123396 = true := by
  decide +kernel
def t123395 : CertTree := (.conflictDup 0 3 8 10)
theorem t123395_ok : checkTreeNode 12 85 12 [1,5,8,0,10,2,0,9,11,3,4] [] [] t123395 = true := by
  decide +kernel
def t123394 : CertTree := (.conflictDup 1 3 5 7)
theorem t123394_ok : checkTreeNode 12 85 12 [1,5,8,0,10,2,11,9,0,3,4] [] [] t123394 = true := by
  decide +kernel
def t123393 : CertTree := (.advance 4 6 t161554)
theorem t123393_ok : checkTreeNode 12 85 12 [1,5,8,11,10,2,0,9,0,3,4] [] [] t123393 = true := by
  dsimp only [t123393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161554_ok]
  decide +kernel
def t123392 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123392_ok : checkTreeNode 12 85 12 [1,5,8,0,10,2,0,9,0,3,4] [11] [] t123392 = true := by
  decide +kernel
def t123391 : CertTree := (.conflictDup 2 4 8 11)
theorem t123391_ok : checkTreeNode 12 85 12 [1,5,8,10,0,2,0,9,11,3,4] [] [] t123391 = true := by
  decide +kernel
def t123390 : CertTree := (.conflictDup 1 3 5 7)
theorem t123390_ok : checkTreeNode 12 85 12 [1,5,8,10,0,2,11,9,0,3,4] [] [] t123390 = true := by
  decide +kernel
def t123389 : CertTree := (.conflictDup 1 3 4 6)
theorem t123389_ok : checkTreeNode 12 85 12 [1,5,8,10,11,2,0,9,0,3,4] [] [] t123389 = true := by
  decide +kernel
def t123388 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123388_ok : checkTreeNode 12 85 12 [1,5,8,10,0,2,0,9,0,3,4] [11] [] t123388 = true := by
  decide +kernel
def t123387 : CertTree := (.conflictDup 0 3 8 10)
theorem t123387_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,0,10,11,3,4] [] [] t123387 = true := by
  decide +kernel
def t123386 : CertTree := (.conflictDup 0 4 5 8)
theorem t123386_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,11,10,0,3,4] [] [] t123386 = true := by
  decide +kernel
def t123385 : CertTree := (.conflictDup 1 3 4 6)
theorem t123385_ok : checkTreeNode 12 85 12 [1,5,8,9,11,2,0,10,0,3,4] [] [] t123385 = true := by
  decide +kernel
def t123384 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123384_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,0,10,0,3,4] [11] [] t123384 = true := by
  decide +kernel
def t86432 : CertTree := (.branch false t123449 [(2,t123450),(3,t123451),(4,t123452),(8,t123453)])
theorem t86432_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,8,9,0,3,4] [] [] t86432 = true := by
  dsimp only [t86432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123449_ok,t123450_ok,t123451_ok,t123452_ok,t123453_ok]
  decide +kernel
def t86431 : CertTree := (.branch false t123444 [(2,t123445),(4,t123446),(7,t123447),(8,t123448)])
theorem t86431_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,8,0,0,3,4] [] [] t86431 = true := by
  dsimp only [t86431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123444_ok,t123445_ok,t123446_ok,t123447_ok,t123448_ok]
  decide +kernel
def t86430 : CertTree := (.branch false t123439 [(2,t123440),(3,t123441),(6,t123442),(8,t123443)])
theorem t86430_ok : checkTreeNode 12 85 11 [1,5,0,0,8,2,0,9,0,3,4] [] [] t86430 = true := by
  dsimp only [t86430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123439_ok,t123440_ok,t123441_ok,t123442_ok,t123443_ok]
  decide +kernel
def t86429 : CertTree := (.branch false t123434 [(2,t123435),(6,t123436),(7,t123437),(8,t123438)])
theorem t86429_ok : checkTreeNode 12 85 11 [1,5,0,9,8,2,0,0,0,3,4] [] [] t86429 = true := by
  dsimp only [t86429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123434_ok,t123435_ok,t123436_ok,t123437_ok,t123438_ok]
  decide +kernel
def t86428 : CertTree := (.branch false t123430 [(2,t123431),(4,t123432),(6,t123433)])
theorem t86428_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,0,10,9,3,4] [] [] t86428 = true := by
  dsimp only [t86428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123430_ok,t123431_ok,t123432_ok,t123433_ok]
  decide +kernel
def t86427 : CertTree := (.conflictDup 5 7 8 10)
theorem t86427_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,10,0,9,3,4] [] [] t86427 = true := by
  decide +kernel
def t86426 : CertTree := (.conflictDup 4 6 8 10)
theorem t86426_ok : checkTreeNode 12 85 11 [1,5,0,8,10,2,0,0,9,3,4] [] [] t86426 = true := by
  decide +kernel
def t86425 : CertTree := (.conflictDup 0 3 8 11)
theorem t86425_ok : checkTreeNode 12 85 11 [1,5,10,8,0,2,0,0,9,3,4] [] [] t86425 = true := by
  decide +kernel
def t86424 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86424_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,0,0,9,3,4] [10] [] t86424 = true := by
  decide +kernel
def t86423 : CertTree := (.branch false t123426 [(2,t123427),(4,t123428),(6,t123429)])
theorem t86423_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,0,9,10,3,4] [] [] t86423 = true := by
  dsimp only [t86423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123426_ok,t123427_ok,t123428_ok,t123429_ok]
  decide +kernel
def t86422 : CertTree := (.branch false t123422 [(2,t123423),(4,t123424),(8,t123425)])
theorem t86422_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,10,9,0,3,4] [] [] t86422 = true := by
  dsimp only [t86422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123422_ok,t123423_ok,t123424_ok,t123425_ok]
  decide +kernel
def t86421 : CertTree := (.branch false t123418 [(2,t123419),(6,t123420),(8,t123421)])
theorem t86421_ok : checkTreeNode 12 85 11 [1,5,0,8,10,2,0,9,0,3,4] [] [] t86421 = true := by
  dsimp only [t86421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123418_ok,t123419_ok,t123420_ok,t123421_ok]
  decide +kernel
def t86420 : CertTree := (.branch false t123414 [(4,t123415),(6,t123416),(8,t123417)])
theorem t86420_ok : checkTreeNode 12 85 11 [1,5,10,8,0,2,0,9,0,3,4] [] [] t86420 = true := by
  dsimp only [t86420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123414_ok,t123415_ok,t123416_ok,t123417_ok]
  decide +kernel
def t86419 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86419_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,0,9,0,3,4] [10] [] t86419 = true := by
  decide +kernel
def t86418 : CertTree := (.advance 5 7 t123413)
theorem t86418_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,9,0,10,3,4] [] [] t86418 = true := by
  dsimp only [t86418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123413_ok]
  decide +kernel
def t86417 : CertTree := (.advance 5 7 t123412)
theorem t86417_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,9,10,0,3,4] [] [] t86417 = true := by
  dsimp only [t86417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123412_ok]
  decide +kernel
def t86416 : CertTree := (.advance 5 7 t123411)
theorem t86416_ok : checkTreeNode 12 85 11 [1,5,0,8,10,2,9,0,0,3,4] [] [] t86416 = true := by
  dsimp only [t86416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123411_ok]
  decide +kernel
def t86415 : CertTree := (.advance 5 7 t123410)
theorem t86415_ok : checkTreeNode 12 85 11 [1,5,10,8,0,2,9,0,0,3,4] [] [] t86415 = true := by
  dsimp only [t86415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123410_ok]
  decide +kernel
def t86414 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86414_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,9,0,0,3,4] [10] [] t86414 = true := by
  decide +kernel
def t86413 : CertTree := (.conflictDup 3 5 8 11)
theorem t86413_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,0,0,10,3,4] [] [] t86413 = true := by
  decide +kernel
def t86412 : CertTree := (.advance 4 6 t123409)
theorem t86412_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,0,10,0,3,4] [] [] t86412 = true := by
  dsimp only [t86412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123409_ok]
  decide +kernel
def t86411 : CertTree := (.advance 4 6 t123408)
theorem t86411_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,10,0,0,3,4] [] [] t86411 = true := by
  dsimp only [t86411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123408_ok]
  decide +kernel
def t86410 : CertTree := (.dual 10 [(1,p 0xbae890730739439c8),(2,p 0x2a89e39cc),(2,p 0x4210)] [])
theorem t86410_ok : checkTreeNode 12 85 11 [1,5,10,8,9,2,0,0,0,3,4] [] [] t86410 = true := by
  decide +kernel
def t86409 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t86409_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,0,0,0,3,4] [10] [] t86409 = true := by
  decide +kernel
def t86408 : CertTree := (.conflictDup 2 4 8 11)
theorem t86408_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,0,0,10,3,4] [] [] t86408 = true := by
  decide +kernel
def t86407 : CertTree := (.branch false t123404 [(4,t123405),(6,t123406),(8,t123407)])
theorem t86407_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,0,10,0,3,4] [] [] t86407 = true := by
  dsimp only [t86407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123404_ok,t123405_ok,t123406_ok,t123407_ok]
  decide +kernel
def t86406 : CertTree := (.branch false t123400 [(4,t123401),(7,t123402),(8,t123403)])
theorem t86406_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,10,0,0,3,4] [] [] t86406 = true := by
  dsimp only [t86406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123400_ok,t123401_ok,t123402_ok,t123403_ok]
  decide +kernel
def t86405 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t86405_ok : checkTreeNode 12 85 11 [1,5,9,8,10,2,0,0,0,3,4] [] [] t86405 = true := by
  decide +kernel
def t86404 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t86404_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,0,0,0,3,4] [10] [] t86404 = true := by
  decide +kernel
def t86403 : CertTree := (.conflictDup 1 3 8 10)
theorem t86403_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,0,9,10,3,4] [] [] t86403 = true := by
  decide +kernel
def t86402 : CertTree := (.branch false t123396 [(3,t123397),(4,t123398),(8,t123399)])
theorem t86402_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,10,9,0,3,4] [] [] t86402 = true := by
  dsimp only [t86402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123396_ok,t123397_ok,t123398_ok,t123399_ok]
  decide +kernel
def t86401 : CertTree := (.branch false t123392 [(3,t123393),(6,t123394),(8,t123395)])
theorem t86401_ok : checkTreeNode 12 85 11 [1,5,8,0,10,2,0,9,0,3,4] [] [] t86401 = true := by
  dsimp only [t86401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123392_ok,t123393_ok,t123394_ok,t123395_ok]
  decide +kernel
def t86400 : CertTree := (.branch false t123388 [(4,t123389),(6,t123390),(8,t123391)])
theorem t86400_ok : checkTreeNode 12 85 11 [1,5,8,10,0,2,0,9,0,3,4] [] [] t86400 = true := by
  dsimp only [t86400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123388_ok,t123389_ok,t123390_ok,t123391_ok]
  decide +kernel
def t86399 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86399_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,0,9,0,3,4] [10] [] t86399 = true := by
  decide +kernel
def t86398 : CertTree := (.conflictDup 2 4 8 11)
theorem t86398_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,0,0,10,3,4] [] [] t86398 = true := by
  decide +kernel
def t86397 : CertTree := (.branch false t123384 [(4,t123385),(6,t123386),(8,t123387)])
theorem t86397_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,0,10,0,3,4] [] [] t86397 = true := by
  dsimp only [t86397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123384_ok,t123385_ok,t123386_ok,t123387_ok]
  decide +kernel
def t86396 : CertTree := (.dual 10000 [(3333,p 0x548420314a),(3334,p 0x4c8420294a),(3333,p 0x4210)] [])
theorem t86396_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,10,0,0,3,4] [] [] t86396 = true := by
  decide +kernel
def t86395 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t86395_ok : checkTreeNode 12 85 11 [1,5,8,9,10,2,0,0,0,3,4] [] [] t86395 = true := by
  decide +kernel
def t86394 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t86394_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,0,0,0,3,4] [10] [] t86394 = true := by
  decide +kernel
def t50543 : CertTree := (.dual 2 [(1,p 0x842069218c6),(1,p 0x21081218c6)] [])
theorem t50543_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,8,0,9,3,4] [] [] t50543 = true := by
  decide +kernel
def t50542 : CertTree := (.advance 5 7 t86432)
theorem t50542_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,8,9,0,3,4] [] [] t50542 = true := by
  dsimp only [t50542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86432_ok]
  decide +kernel
def t50541 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t50541_ok : checkTreeNode 12 85 10 [1,5,0,0,9,2,8,0,0,3,4] [] [] t50541 = true := by
  decide +kernel
def t50540 : CertTree := (.advance 5 7 t86431)
theorem t50540_ok : checkTreeNode 12 85 10 [1,5,0,9,0,2,8,0,0,3,4] [] [] t50540 = true := by
  dsimp only [t50540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86431_ok]
  decide +kernel
def t50539 : CertTree := (.dual 2 [(1,p 0x1521081a2108),(1,p 0x84202108)] [])
theorem t50539_ok : checkTreeNode 12 85 10 [1,5,9,0,0,2,8,0,0,3,4] [] [] t50539 = true := by
  decide +kernel
def t50538 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t50538_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,8,0,0,3,4] [9] [] t50538 = true := by
  decide +kernel
def t50537 : CertTree := (.dual 2 [(1,p 0x44f1ce61218c6),(1,p 0x21081218c6)] [])
theorem t50537_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,0,9,3,4] [] [] t50537 = true := by
  decide +kernel
def t50536 : CertTree := (.advance 4 6 t86430)
theorem t50536_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,9,0,3,4] [] [] t50536 = true := by
  dsimp only [t50536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86430_ok]
  decide +kernel
def t50535 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t50535_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,9,0,0,3,4] [] [] t50535 = true := by
  decide +kernel
def t50534 : CertTree := (.advance 4 6 t86429)
theorem t50534_ok : checkTreeNode 12 85 10 [1,5,0,9,8,2,0,0,0,3,4] [] [] t50534 = true := by
  dsimp only [t50534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86429_ok]
  decide +kernel
def t50533 : CertTree := (.dual 10000 [(3333,p 0x5513c73982108),(3334,p 0x1344739c2108),(3333,p 0x84202108)] [])
theorem t50533_ok : checkTreeNode 12 85 10 [1,5,9,0,8,2,0,0,0,3,4] [] [] t50533 = true := by
  decide +kernel
def t50532 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t50532_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,0,0,3,4] [9] [] t50532 = true := by
  decide +kernel
def t50531 : CertTree := (.branch false t86424 [(2,t86425),(4,t86426),(6,t86427),(7,t86428)])
theorem t50531_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,0,9,3,4] [] [] t50531 = true := by
  dsimp only [t50531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86424_ok,t86425_ok,t86426_ok,t86427_ok,t86428_ok]
  decide +kernel
def t50530 : CertTree := (.branch false t86419 [(2,t86420),(4,t86421),(6,t86422),(8,t86423)])
theorem t50530_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,9,0,3,4] [] [] t50530 = true := by
  dsimp only [t50530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86419_ok,t86420_ok,t86421_ok,t86422_ok,t86423_ok]
  decide +kernel
def t50529 : CertTree := (.branch false t86414 [(2,t86415),(4,t86416),(7,t86417),(8,t86418)])
theorem t50529_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,9,0,0,3,4] [] [] t50529 = true := by
  dsimp only [t50529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86414_ok,t86415_ok,t86416_ok,t86417_ok,t86418_ok]
  decide +kernel
def t50528 : CertTree := (.branch false t86409 [(2,t86410),(6,t86411),(7,t86412),(8,t86413)])
theorem t50528_ok : checkTreeNode 12 85 10 [1,5,0,8,9,2,0,0,0,3,4] [] [] t50528 = true := by
  dsimp only [t50528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86409_ok,t86410_ok,t86411_ok,t86412_ok,t86413_ok]
  decide +kernel
def t50527 : CertTree := (.branch false t86404 [(4,t86405),(6,t86406),(7,t86407),(8,t86408)])
theorem t50527_ok : checkTreeNode 12 85 10 [1,5,9,8,0,2,0,0,0,3,4] [] [] t50527 = true := by
  dsimp only [t50527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86404_ok,t86405_ok,t86406_ok,t86407_ok,t86408_ok]
  decide +kernel
def t50526 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50526_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,0,0,3,4] [9] [] t50526 = true := by
  decide +kernel
def t50525 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t50525_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,0,9,3,4] [] [] t50525 = true := by
  decide +kernel
def t50524 : CertTree := (.branch false t86399 [(3,t86400),(4,t86401),(6,t86402),(8,t86403)])
theorem t50524_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,9,0,3,4] [] [] t50524 = true := by
  dsimp only [t50524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86399_ok,t86400_ok,t86401_ok,t86402_ok,t86403_ok]
  decide +kernel
def t50523 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t50523_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,9,0,0,3,4] [] [] t50523 = true := by
  decide +kernel
def t50522 : CertTree := (.dual 10000 [(3333,p 0x5513c73982108),(3334,p 0x1344739c2108),(3333,p 0x84202108)] [])
theorem t50522_ok : checkTreeNode 12 85 10 [1,5,8,0,9,2,0,0,0,3,4] [] [] t50522 = true := by
  decide +kernel
def t50521 : CertTree := (.branch false t86394 [(4,t86395),(6,t86396),(7,t86397),(8,t86398)])
theorem t50521_ok : checkTreeNode 12 85 10 [1,5,8,9,0,2,0,0,0,3,4] [] [] t50521 = true := by
  dsimp only [t50521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86394_ok,t86395_ok,t86396_ok,t86397_ok,t86398_ok]
  decide +kernel
def t50520 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t50520_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,0,0,3,4] [9] [] t50520 = true := by
  decide +kernel
def t26356 : CertTree := (.branch false t50538 [(2,t50539),(3,t50540),(4,t50541),(7,t50542),(8,t50543)])
theorem t26356_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,8,0,0,3,4] [] [] t26356 = true := by
  dsimp only [t26356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50538_ok,t50539_ok,t50540_ok,t50541_ok,t50542_ok,t50543_ok]
  decide +kernel
def t26355 : CertTree := (.branch false t50532 [(2,t50533),(3,t50534),(6,t50535),(7,t50536),(8,t50537)])
theorem t26355_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,0,0,0,3,4] [] [] t26355 = true := by
  dsimp only [t26355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50532_ok,t50533_ok,t50534_ok,t50535_ok,t50536_ok,t50537_ok]
  decide +kernel
def t26354 : CertTree := (.branch false t50526 [(2,t50527),(4,t50528),(6,t50529),(7,t50530),(8,t50531)])
theorem t26354_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,0,0,0,3,4] [] [] t26354 = true := by
  dsimp only [t26354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50526_ok,t50527_ok,t50528_ok,t50529_ok,t50530_ok,t50531_ok]
  decide +kernel
def t26353 : CertTree := (.branch false t50520 [(3,t50521),(4,t50522),(6,t50523),(7,t50524),(8,t50525)])
theorem t26353_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,0,0,0,3,4] [] [] t26353 = true := by
  dsimp only [t26353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50520_ok,t50521_ok,t50522_ok,t50523_ok,t50524_ok,t50525_ok]
  decide +kernel
end Pure12L85
