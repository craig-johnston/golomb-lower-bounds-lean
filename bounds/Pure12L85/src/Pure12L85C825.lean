import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210576 : CertTree := (.conflictDup 1 5 7 11)
theorem t210576_ok : checkTreeNode 12 85 17 [1,4,16,7,3,11,12,13,9,6,2] [] [] t210576 = true := by
  decide +kernel
def t210575 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210575_ok : checkTreeNode 12 85 17 [1,4,0,7,3,11,12,13,9,6,2] [16] [] t210575 = true := by
  decide +kernel
def t209275 : CertTree := (.conflictDup 0 3 8 11)
theorem t209275_ok : checkTreeNode 12 85 16 [1,4,15,11,3,7,9,13,12,6,2] [] [] t209275 = true := by
  decide +kernel
def t209274 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209274_ok : checkTreeNode 12 85 16 [1,4,0,11,3,7,9,13,12,6,2] [15] [] t209274 = true := by
  decide +kernel
def t209273 : CertTree := (.branch false t210575 [(2,t210576)])
theorem t209273_ok : checkTreeNode 12 85 16 [1,4,0,7,3,11,12,13,9,6,2] [] [] t209273 = true := by
  dsimp only [t209273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210575_ok,t210576_ok]
  decide +kernel
def t205213 : CertTree := (.conflictDup 3 6 8 11)
theorem t205213_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,7,11,14,6,2] [] [] t205213 = true := by
  decide +kernel
def t205212 : CertTree := (.conflictDup 1 3 6 8)
theorem t205212_ok : checkTreeNode 12 85 15 [1,4,14,10,3,9,7,11,0,6,2] [] [] t205212 = true := by
  decide +kernel
def t205211 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205211_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,7,11,0,6,2] [14] [] t205211 = true := by
  decide +kernel
def t205210 : CertTree := (.conflictDup 3 6 8 11)
theorem t205210_ok : checkTreeNode 12 85 15 [1,4,0,9,3,10,7,11,14,6,2] [] [] t205210 = true := by
  decide +kernel
def t205209 : CertTree := (.conflictDup 1 3 6 8)
theorem t205209_ok : checkTreeNode 12 85 15 [1,4,14,9,3,10,7,11,0,6,2] [] [] t205209 = true := by
  decide +kernel
def t205208 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205208_ok : checkTreeNode 12 85 15 [1,4,0,9,3,10,7,11,0,6,2] [14] [] t205208 = true := by
  decide +kernel
def t205207 : CertTree := (.branch false t209274 [(2,t209275)])
theorem t205207_ok : checkTreeNode 12 85 15 [1,4,0,11,3,7,9,13,12,6,2] [] [] t205207 = true := by
  dsimp only [t205207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209274_ok,t209275_ok]
  decide +kernel
def t205206 : CertTree := (.advance 8 10 t209273)
theorem t205206_ok : checkTreeNode 12 85 15 [1,4,0,7,3,11,12,13,9,6,2] [] [] t205206 = true := by
  dsimp only [t205206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209273_ok]
  decide +kernel
def t194502 : CertTree := (.conflictDup 4 7 8 10)
theorem t194502_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,7,10,13,6,2] [] [] t194502 = true := by
  decide +kernel
def t194501 : CertTree := (.conflictDup 1 3 6 8)
theorem t194501_ok : checkTreeNode 12 85 14 [1,4,13,11,3,9,7,10,0,6,2] [] [] t194501 = true := by
  decide +kernel
def t194500 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194500_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,7,10,0,6,2] [13] [] t194500 = true := by
  decide +kernel
def t194499 : CertTree := (.branch false t205211 [(2,t205212),(8,t205213)])
theorem t194499_ok : checkTreeNode 12 85 14 [1,4,0,10,3,9,7,11,0,6,2] [] [] t194499 = true := by
  dsimp only [t194499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205211_ok,t205212_ok,t205213_ok]
  decide +kernel
def t194498 : CertTree := (.conflictDup 4 7 8 10)
theorem t194498_ok : checkTreeNode 12 85 14 [1,4,10,0,3,9,7,11,13,6,2] [] [] t194498 = true := by
  decide +kernel
def t194497 : CertTree := (.conflictDup 1 4 5 8)
theorem t194497_ok : checkTreeNode 12 85 14 [1,4,10,13,3,9,7,11,0,6,2] [] [] t194497 = true := by
  decide +kernel
def t194496 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194496_ok : checkTreeNode 12 85 14 [1,4,10,0,3,9,7,11,0,6,2] [13] [] t194496 = true := by
  decide +kernel
def t194495 : CertTree := (.conflictDup 4 7 8 11)
theorem t194495_ok : checkTreeNode 12 85 14 [1,4,0,9,3,11,7,10,13,6,2] [] [] t194495 = true := by
  decide +kernel
def t194494 : CertTree := (.conflictDup 1 3 6 8)
theorem t194494_ok : checkTreeNode 12 85 14 [1,4,13,9,3,11,7,10,0,6,2] [] [] t194494 = true := by
  decide +kernel
def t194493 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194493_ok : checkTreeNode 12 85 14 [1,4,0,9,3,11,7,10,0,6,2] [13] [] t194493 = true := by
  decide +kernel
def t194492 : CertTree := (.conflictDup 2 5 7 9)
theorem t194492_ok : checkTreeNode 12 85 14 [1,4,11,9,3,0,7,10,13,6,2] [] [] t194492 = true := by
  decide +kernel
def t194491 : CertTree := (.conflictDup 2 4 5 7)
theorem t194491_ok : checkTreeNode 12 85 14 [1,4,11,9,3,13,7,10,0,6,2] [] [] t194491 = true := by
  decide +kernel
def t194490 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194490_ok : checkTreeNode 12 85 14 [1,4,11,9,3,0,7,10,0,6,2] [13] [] t194490 = true := by
  decide +kernel
def t194489 : CertTree := (.branch false t205208 [(2,t205209),(8,t205210)])
theorem t194489_ok : checkTreeNode 12 85 14 [1,4,0,9,3,10,7,11,0,6,2] [] [] t194489 = true := by
  dsimp only [t194489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205208_ok,t205209_ok,t205210_ok]
  decide +kernel
def t194488 : CertTree := (.conflictDup 3 6 6 8)
theorem t194488_ok : checkTreeNode 12 85 14 [1,4,0,13,3,7,12,11,9,6,2] [] [] t194488 = true := by
  decide +kernel
def t194487 : CertTree := (.conflictDup 1 3 8 11)
theorem t194487_ok : checkTreeNode 12 85 14 [1,4,13,0,3,7,12,11,9,6,2] [] [] t194487 = true := by
  decide +kernel
def t194486 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t194486_ok : checkTreeNode 12 85 14 [1,4,0,0,3,7,12,11,9,6,2] [13] [] t194486 = true := by
  decide +kernel
def t194485 : CertTree := (.conflictDup 4 7 7 9)
theorem t194485_ok : checkTreeNode 12 85 14 [1,4,0,11,3,7,12,13,9,6,2] [] [] t194485 = true := by
  decide +kernel
def t194484 : CertTree := (.conflictDup 1 3 8 11)
theorem t194484_ok : checkTreeNode 12 85 14 [1,4,13,11,3,7,12,0,9,6,2] [] [] t194484 = true := by
  decide +kernel
def t194483 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194483_ok : checkTreeNode 12 85 14 [1,4,0,11,3,7,12,0,9,6,2] [13] [] t194483 = true := by
  decide +kernel
def t194482 : CertTree := (.conflictDup 5 7 7 9)
theorem t194482_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,13,9,11,6,2] [] [] t194482 = true := by
  decide +kernel
def t194481 : CertTree := (.conflictDup 1 3 8 10)
theorem t194481_ok : checkTreeNode 12 85 14 [1,4,13,12,3,7,0,9,11,6,2] [] [] t194481 = true := by
  decide +kernel
def t194480 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194480_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,0,9,11,6,2] [13] [] t194480 = true := by
  decide +kernel
def t194479 : CertTree := (.conflictDup 4 7 8 11)
theorem t194479_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,11,9,13,6,2] [] [] t194479 = true := by
  decide +kernel
def t194478 : CertTree := (.conflictDup 0 3 5 7)
theorem t194478_ok : checkTreeNode 12 85 14 [1,4,13,12,3,7,11,9,0,6,2] [] [] t194478 = true := by
  decide +kernel
def t194477 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194477_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,11,9,0,6,2] [13] [] t194477 = true := by
  decide +kernel
def t194476 : CertTree := (.conflictDup 4 7 8 11)
theorem t194476_ok : checkTreeNode 12 85 14 [1,4,12,0,3,7,11,9,13,6,2] [] [] t194476 = true := by
  decide +kernel
def t194475 : CertTree := (.conflictDup 0 4 4 8)
theorem t194475_ok : checkTreeNode 12 85 14 [1,4,12,13,3,7,11,9,0,6,2] [] [] t194475 = true := by
  decide +kernel
def t194474 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194474_ok : checkTreeNode 12 85 14 [1,4,12,0,3,7,11,9,0,6,2] [13] [] t194474 = true := by
  decide +kernel
def t194473 : CertTree := (.conflictDup 3 6 8 11)
theorem t194473_ok : checkTreeNode 12 85 14 [1,4,12,11,3,7,0,9,13,6,2] [] [] t194473 = true := by
  decide +kernel
def t194472 : CertTree := (.conflictDup 2 4 4 7)
theorem t194472_ok : checkTreeNode 12 85 14 [1,4,12,11,3,7,13,9,0,6,2] [] [] t194472 = true := by
  decide +kernel
def t194471 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t194471_ok : checkTreeNode 12 85 14 [1,4,12,11,3,7,0,9,0,6,2] [13] [] t194471 = true := by
  decide +kernel
def t194470 : CertTree := (.conflictDup 5 7 8 11)
theorem t194470_ok : checkTreeNode 12 85 14 [1,4,11,0,3,7,13,9,12,6,2] [] [] t194470 = true := by
  decide +kernel
def t194469 : CertTree := (.conflictDup 0 4 7 11)
theorem t194469_ok : checkTreeNode 12 85 14 [1,4,11,13,3,7,0,9,12,6,2] [] [] t194469 = true := by
  decide +kernel
def t194468 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194468_ok : checkTreeNode 12 85 14 [1,4,11,0,3,7,0,9,12,6,2] [13] [] t194468 = true := by
  decide +kernel
def t194467 : CertTree := (.conflictDup 6 8 8 11)
theorem t194467_ok : checkTreeNode 12 85 14 [1,4,11,0,3,7,12,9,13,6,2] [] [] t194467 = true := by
  decide +kernel
def t194466 : CertTree := (.conflictDup 1 4 5 8)
theorem t194466_ok : checkTreeNode 12 85 14 [1,4,11,13,3,7,12,9,0,6,2] [] [] t194466 = true := by
  decide +kernel
def t194465 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194465_ok : checkTreeNode 12 85 14 [1,4,11,0,3,7,12,9,0,6,2] [13] [] t194465 = true := by
  decide +kernel
def t194464 : CertTree := (.conflictDup 4 7 8 10)
theorem t194464_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,9,11,13,6,2] [] [] t194464 = true := by
  decide +kernel
def t194463 : CertTree := (.conflictDup 0 4 4 8)
theorem t194463_ok : checkTreeNode 12 85 14 [1,4,13,12,3,7,9,11,0,6,2] [] [] t194463 = true := by
  decide +kernel
def t194462 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194462_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,9,11,0,6,2] [13] [] t194462 = true := by
  decide +kernel
def t194461 : CertTree := (.advance 3 5 t205207)
theorem t194461_ok : checkTreeNode 12 85 14 [1,4,0,11,3,7,9,13,12,6,2] [] [] t194461 = true := by
  dsimp only [t194461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205207_ok]
  decide +kernel
def t194460 : CertTree := (.conflictDup 0 3 8 10)
theorem t194460_ok : checkTreeNode 12 85 14 [1,4,13,11,3,7,9,0,12,6,2] [] [] t194460 = true := by
  decide +kernel
def t194459 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194459_ok : checkTreeNode 12 85 14 [1,4,0,11,3,7,9,0,12,6,2] [13] [] t194459 = true := by
  decide +kernel
def t194458 : CertTree := (.conflictDup 4 7 7 11)
theorem t194458_ok : checkTreeNode 12 85 14 [1,4,0,7,3,13,12,11,9,6,2] [] [] t194458 = true := by
  decide +kernel
def t194457 : CertTree := (.conflictDup 1 3 8 11)
theorem t194457_ok : checkTreeNode 12 85 14 [1,4,13,7,3,0,12,11,9,6,2] [] [] t194457 = true := by
  decide +kernel
def t194456 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194456_ok : checkTreeNode 12 85 14 [1,4,0,7,3,0,12,11,9,6,2] [13] [] t194456 = true := by
  decide +kernel
def t194455 : CertTree := (.conflictDup 4 7 7 10)
theorem t194455_ok : checkTreeNode 12 85 14 [1,4,0,7,3,13,11,12,9,6,2] [] [] t194455 = true := by
  decide +kernel
def t194454 : CertTree := (.conflictDup 1 3 8 11)
theorem t194454_ok : checkTreeNode 12 85 14 [1,4,13,7,3,0,11,12,9,6,2] [] [] t194454 = true := by
  decide +kernel
def t194453 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194453_ok : checkTreeNode 12 85 14 [1,4,0,7,3,0,11,12,9,6,2] [13] [] t194453 = true := by
  decide +kernel
def t194452 : CertTree := (.advance 4 6 t205206)
theorem t194452_ok : checkTreeNode 12 85 14 [1,4,0,7,3,11,12,13,9,6,2] [] [] t194452 = true := by
  dsimp only [t194452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205206_ok]
  decide +kernel
def t194451 : CertTree := (.conflictDup 1 3 8 11)
theorem t194451_ok : checkTreeNode 12 85 14 [1,4,13,7,3,11,12,0,9,6,2] [] [] t194451 = true := by
  decide +kernel
def t194450 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194450_ok : checkTreeNode 12 85 14 [1,4,0,7,3,11,12,0,9,6,2] [13] [] t194450 = true := by
  decide +kernel
def t194449 : CertTree := (.conflictDup 4 7 7 11)
theorem t194449_ok : checkTreeNode 12 85 14 [1,4,0,7,3,13,12,9,11,6,2] [] [] t194449 = true := by
  decide +kernel
def t194448 : CertTree := (.conflictDup 1 3 8 10)
theorem t194448_ok : checkTreeNode 12 85 14 [1,4,13,7,3,0,12,9,11,6,2] [] [] t194448 = true := by
  decide +kernel
def t194447 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194447_ok : checkTreeNode 12 85 14 [1,4,0,7,3,0,12,9,11,6,2] [13] [] t194447 = true := by
  decide +kernel
def t194446 : CertTree := (.conflictDup 4 7 7 11)
theorem t194446_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,13,9,11,6,2] [] [] t194446 = true := by
  decide +kernel
def t194445 : CertTree := (.conflictDup 1 3 8 10)
theorem t194445_ok : checkTreeNode 12 85 14 [1,4,13,7,3,12,0,9,11,6,2] [] [] t194445 = true := by
  decide +kernel
def t194444 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194444_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,0,9,11,6,2] [13] [] t194444 = true := by
  decide +kernel
def t194443 : CertTree := (.conflictDup 3 6 7 9)
theorem t194443_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,11,9,13,6,2] [] [] t194443 = true := by
  decide +kernel
def t194442 : CertTree := (.conflictDup 2 4 6 8)
theorem t194442_ok : checkTreeNode 12 85 14 [1,4,13,7,3,12,11,9,0,6,2] [] [] t194442 = true := by
  decide +kernel
def t194441 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194441_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,11,9,0,6,2] [13] [] t194441 = true := by
  decide +kernel
def t194440 : CertTree := (.conflictDup 3 6 7 9)
theorem t194440_ok : checkTreeNode 12 85 14 [1,4,0,7,3,13,9,12,11,6,2] [] [] t194440 = true := by
  decide +kernel
def t194439 : CertTree := (.conflictDup 1 3 8 10)
theorem t194439_ok : checkTreeNode 12 85 14 [1,4,13,7,3,0,9,12,11,6,2] [] [] t194439 = true := by
  decide +kernel
def t194438 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194438_ok : checkTreeNode 12 85 14 [1,4,0,7,3,0,9,12,11,6,2] [13] [] t194438 = true := by
  decide +kernel
def t194437 : CertTree := (.conflictDup 4 7 7 9)
theorem t194437_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,9,13,11,6,2] [] [] t194437 = true := by
  decide +kernel
def t194436 : CertTree := (.conflictDup 1 3 8 10)
theorem t194436_ok : checkTreeNode 12 85 14 [1,4,13,7,3,12,9,0,11,6,2] [] [] t194436 = true := by
  decide +kernel
def t194435 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194435_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,9,0,11,6,2] [13] [] t194435 = true := by
  decide +kernel
def t194434 : CertTree := (.conflictDup 5 7 8 11)
theorem t194434_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,9,11,13,6,2] [] [] t194434 = true := by
  decide +kernel
def t194433 : CertTree := (.conflictDup 2 4 6 8)
theorem t194433_ok : checkTreeNode 12 85 14 [1,4,13,7,3,12,9,11,0,6,2] [] [] t194433 = true := by
  decide +kernel
def t194432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194432_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,9,11,0,6,2] [13] [] t194432 = true := by
  decide +kernel
def t172942 : CertTree := (.conflictDup 4 6 8 10)
theorem t172942_ok : checkTreeNode 12 85 13 [1,4,0,10,3,12,7,11,9,6,2] [] [] t172942 = true := by
  decide +kernel
def t172941 : CertTree := (.conflictDup 0 3 8 11)
theorem t172941_ok : checkTreeNode 12 85 13 [1,4,12,10,3,0,7,11,9,6,2] [] [] t172941 = true := by
  decide +kernel
def t172940 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172940_ok : checkTreeNode 12 85 13 [1,4,0,10,3,0,7,11,9,6,2] [12] [] t172940 = true := by
  decide +kernel
def t172939 : CertTree := (.conflictDup 4 7 7 9)
theorem t172939_ok : checkTreeNode 12 85 13 [1,4,0,10,3,11,7,12,9,6,2] [] [] t172939 = true := by
  decide +kernel
def t172938 : CertTree := (.conflictDup 0 3 8 11)
theorem t172938_ok : checkTreeNode 12 85 13 [1,4,12,10,3,11,7,0,9,6,2] [] [] t172938 = true := by
  decide +kernel
def t172937 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t172937_ok : checkTreeNode 12 85 13 [1,4,0,10,3,11,7,0,9,6,2] [12] [] t172937 = true := by
  decide +kernel
def t172936 : CertTree := (.conflictDup 4 7 8 11)
theorem t172936_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,7,9,12,6,2] [] [] t172936 = true := by
  decide +kernel
def t172935 : CertTree := (.conflictDup 1 3 6 8)
theorem t172935_ok : checkTreeNode 12 85 13 [1,4,12,11,3,10,7,9,0,6,2] [] [] t172935 = true := by
  decide +kernel
def t172934 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172934_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,7,9,0,6,2] [12] [] t172934 = true := by
  decide +kernel
def t172933 : CertTree := (.conflictDup 5 7 8 11)
theorem t172933_ok : checkTreeNode 12 85 13 [1,4,0,10,3,12,7,9,11,6,2] [] [] t172933 = true := by
  decide +kernel
def t172932 : CertTree := (.conflictDup 0 3 8 10)
theorem t172932_ok : checkTreeNode 12 85 13 [1,4,12,10,3,0,7,9,11,6,2] [] [] t172932 = true := by
  decide +kernel
def t172931 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172931_ok : checkTreeNode 12 85 13 [1,4,0,10,3,0,7,9,11,6,2] [12] [] t172931 = true := by
  decide +kernel
def t172930 : CertTree := (.conflictDup 5 7 8 10)
theorem t172930_ok : checkTreeNode 12 85 13 [1,4,0,10,3,11,7,9,12,6,2] [] [] t172930 = true := by
  decide +kernel
def t172929 : CertTree := (.conflictDup 1 3 6 8)
theorem t172929_ok : checkTreeNode 12 85 13 [1,4,12,10,3,11,7,9,0,6,2] [] [] t172929 = true := by
  decide +kernel
def t172928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172928_ok : checkTreeNode 12 85 13 [1,4,0,10,3,11,7,9,0,6,2] [12] [] t172928 = true := by
  decide +kernel
def t172927 : CertTree := (.conflictDup 5 7 8 11)
theorem t172927_ok : checkTreeNode 12 85 13 [1,4,10,0,3,12,7,9,11,6,2] [] [] t172927 = true := by
  decide +kernel
def t172926 : CertTree := (.conflictDup 1 4 7 10)
theorem t172926_ok : checkTreeNode 12 85 13 [1,4,10,12,3,0,7,9,11,6,2] [] [] t172926 = true := by
  decide +kernel
def t172925 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t172925_ok : checkTreeNode 12 85 13 [1,4,10,0,3,0,7,9,11,6,2] [12] [] t172925 = true := by
  decide +kernel
def t172924 : CertTree := (.branch false t194500 [(2,t194501),(8,t194502)])
theorem t172924_ok : checkTreeNode 12 85 13 [1,4,0,11,3,9,7,10,0,6,2] [] [] t172924 = true := by
  dsimp only [t172924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194500_ok,t194501_ok,t194502_ok]
  decide +kernel
def t172923 : CertTree := (.advance 3 5 t194499)
theorem t172923_ok : checkTreeNode 12 85 13 [1,4,0,10,3,9,7,11,0,6,2] [] [] t172923 = true := by
  dsimp only [t172923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194499_ok]
  decide +kernel
def t172922 : CertTree := (.branch false t194496 [(3,t194497),(8,t194498)])
theorem t172922_ok : checkTreeNode 12 85 13 [1,4,10,0,3,9,7,11,0,6,2] [] [] t172922 = true := by
  dsimp only [t172922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194496_ok,t194497_ok,t194498_ok]
  decide +kernel
def t172921 : CertTree := (.branch false t194493 [(2,t194494),(8,t194495)])
theorem t172921_ok : checkTreeNode 12 85 13 [1,4,0,9,3,11,7,10,0,6,2] [] [] t172921 = true := by
  dsimp only [t172921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194493_ok,t194494_ok,t194495_ok]
  decide +kernel
def t172920 : CertTree := (.branch false t194490 [(5,t194491),(8,t194492)])
theorem t172920_ok : checkTreeNode 12 85 13 [1,4,11,9,3,0,7,10,0,6,2] [] [] t172920 = true := by
  dsimp only [t172920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194490_ok,t194491_ok,t194492_ok]
  decide +kernel
def t172919 : CertTree := (.advance 4 6 t194489)
theorem t172919_ok : checkTreeNode 12 85 13 [1,4,0,9,3,10,7,11,0,6,2] [] [] t172919 = true := by
  dsimp only [t172919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194489_ok]
  decide +kernel
def t172918 : CertTree := (.branch false t194486 [(2,t194487),(3,t194488)])
theorem t172918_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,12,11,9,6,2] [] [] t172918 = true := by
  dsimp only [t172918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194486_ok,t194487_ok,t194488_ok]
  decide +kernel
def t172917 : CertTree := (.conflictDup 3 5 8 10)
theorem t172917_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,0,11,9,6,2] [] [] t172917 = true := by
  decide +kernel
def t172916 : CertTree := (.conflictDup 0 3 8 11)
theorem t172916_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,0,11,9,6,2] [] [] t172916 = true := by
  decide +kernel
def t172915 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172915_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,0,11,9,6,2] [12] [] t172915 = true := by
  decide +kernel
def t172914 : CertTree := (.conflictDup 4 7 7 9)
theorem t172914_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,11,12,9,6,2] [] [] t172914 = true := by
  decide +kernel
def t172913 : CertTree := (.conflictDup 3 5 8 10)
theorem t172913_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,11,0,9,6,2] [] [] t172913 = true := by
  decide +kernel
def t172912 : CertTree := (.conflictDup 0 3 8 11)
theorem t172912_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,11,0,9,6,2] [] [] t172912 = true := by
  decide +kernel
def t172911 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t172911_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,11,0,9,6,2] [12] [] t172911 = true := by
  decide +kernel
def t172910 : CertTree := (.conflictDup 3 6 7 9)
theorem t172910_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,0,12,9,6,2] [] [] t172910 = true := by
  decide +kernel
def t172909 : CertTree := (.branch false t194483 [(2,t194484),(7,t194485)])
theorem t172909_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,12,0,9,6,2] [] [] t172909 = true := by
  dsimp only [t172909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194483_ok,t194484_ok,t194485_ok]
  decide +kernel
def t172908 : CertTree := (.conflictDup 0 3 8 11)
theorem t172908_ok : checkTreeNode 12 85 13 [1,4,12,11,3,7,0,0,9,6,2] [] [] t172908 = true := by
  decide +kernel
def t172907 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t172907_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,0,0,9,6,2] [12] [] t172907 = true := by
  decide +kernel
def t172906 : CertTree := (.conflictDup 5 7 8 11)
theorem t172906_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,12,9,11,6,2] [] [] t172906 = true := by
  decide +kernel
def t172905 : CertTree := (.branch false t194480 [(2,t194481),(6,t194482)])
theorem t172905_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,0,9,11,6,2] [] [] t172905 = true := by
  dsimp only [t172905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194480_ok,t194481_ok,t194482_ok]
  decide +kernel
def t172904 : CertTree := (.conflictDup 0 3 8 10)
theorem t172904_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,0,9,11,6,2] [] [] t172904 = true := by
  decide +kernel
def t172903 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172903_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,0,9,11,6,2] [12] [] t172903 = true := by
  decide +kernel
def t172902 : CertTree := (.conflictDup 6 8 8 11)
theorem t172902_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,11,9,12,6,2] [] [] t172902 = true := by
  decide +kernel
def t172901 : CertTree := (.branch false t194477 [(2,t194478),(8,t194479)])
theorem t172901_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,11,9,0,6,2] [] [] t172901 = true := by
  dsimp only [t172901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194477_ok,t194478_ok,t194479_ok]
  decide +kernel
def t172900 : CertTree := (.branch false t194474 [(3,t194475),(8,t194476)])
theorem t172900_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,11,9,0,6,2] [] [] t172900 = true := by
  dsimp only [t172900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194474_ok,t194475_ok,t194476_ok]
  decide +kernel
def t172899 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t172899_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,11,9,0,6,2] [12] [] t172899 = true := by
  decide +kernel
def t172898 : CertTree := (.conflictDup 3 6 7 9)
theorem t172898_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,0,9,12,6,2] [] [] t172898 = true := by
  decide +kernel
def t172897 : CertTree := (.conflictDup 3 6 6 8)
theorem t172897_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,12,9,0,6,2] [] [] t172897 = true := by
  decide +kernel
def t172896 : CertTree := (.branch false t194471 [(6,t194472),(8,t194473)])
theorem t172896_ok : checkTreeNode 12 85 13 [1,4,12,11,3,7,0,9,0,6,2] [] [] t172896 = true := by
  dsimp only [t172896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194471_ok,t194472_ok,t194473_ok]
  decide +kernel
def t172895 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172895_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,0,9,0,6,2] [12] [] t172895 = true := by
  decide +kernel
def t172894 : CertTree := (.branch false t194468 [(3,t194469),(6,t194470)])
theorem t172894_ok : checkTreeNode 12 85 13 [1,4,11,0,3,7,0,9,12,6,2] [] [] t172894 = true := by
  dsimp only [t172894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194468_ok,t194469_ok,t194470_ok]
  decide +kernel
def t172893 : CertTree := (.branch false t194465 [(3,t194466),(8,t194467)])
theorem t172893_ok : checkTreeNode 12 85 13 [1,4,11,0,3,7,12,9,0,6,2] [] [] t172893 = true := by
  dsimp only [t172893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194465_ok,t194466_ok,t194467_ok]
  decide +kernel
def t172892 : CertTree := (.conflictDup 1 3 3 5)
theorem t172892_ok : checkTreeNode 12 85 13 [1,4,11,12,3,7,0,9,0,6,2] [] [] t172892 = true := by
  decide +kernel
def t172891 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t172891_ok : checkTreeNode 12 85 13 [1,4,11,0,3,7,0,9,0,6,2] [12] [] t172891 = true := by
  decide +kernel
def t172890 : CertTree := (.conflictDup 6 8 8 11)
theorem t172890_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,9,11,12,6,2] [] [] t172890 = true := by
  decide +kernel
def t172889 : CertTree := (.branch false t194462 [(2,t194463),(8,t194464)])
theorem t172889_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,9,11,0,6,2] [] [] t172889 = true := by
  dsimp only [t172889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194462_ok,t194463_ok,t194464_ok]
  decide +kernel
def t172888 : CertTree := (.conflictDup 1 3 5 7)
theorem t172888_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,9,11,0,6,2] [] [] t172888 = true := by
  decide +kernel
def t172887 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t172887_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,9,11,0,6,2] [12] [] t172887 = true := by
  decide +kernel
def t172886 : CertTree := (.branch false t194459 [(2,t194460),(7,t194461)])
theorem t172886_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,9,0,12,6,2] [] [] t172886 = true := by
  dsimp only [t172886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194459_ok,t194460_ok,t194461_ok]
  decide +kernel
def t172885 : CertTree := (.conflictDup 3 6 6 8)
theorem t172885_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,9,12,0,6,2] [] [] t172885 = true := by
  decide +kernel
def t172884 : CertTree := (.conflictDup 1 3 5 7)
theorem t172884_ok : checkTreeNode 12 85 13 [1,4,12,11,3,7,9,0,0,6,2] [] [] t172884 = true := by
  decide +kernel
def t172883 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172883_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,9,0,0,6,2] [12] [] t172883 = true := by
  decide +kernel
def t172882 : CertTree := (.branch false t194456 [(2,t194457),(5,t194458)])
theorem t172882_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,12,11,9,6,2] [] [] t172882 = true := by
  dsimp only [t172882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194456_ok,t194457_ok,t194458_ok]
  decide +kernel
def t172881 : CertTree := (.conflictDup 4 6 8 10)
theorem t172881_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,0,11,9,6,2] [] [] t172881 = true := by
  decide +kernel
def t172880 : CertTree := (.conflictDup 0 3 8 11)
theorem t172880_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,0,11,9,6,2] [] [] t172880 = true := by
  decide +kernel
def t172879 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172879_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,0,11,9,6,2] [12] [] t172879 = true := by
  decide +kernel
def t172878 : CertTree := (.branch false t194453 [(2,t194454),(5,t194455)])
theorem t172878_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,11,12,9,6,2] [] [] t172878 = true := by
  dsimp only [t172878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194453_ok,t194454_ok,t194455_ok]
  decide +kernel
def t172877 : CertTree := (.conflictDup 4 6 8 10)
theorem t172877_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,11,0,9,6,2] [] [] t172877 = true := by
  decide +kernel
def t172876 : CertTree := (.conflictDup 0 3 8 11)
theorem t172876_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,11,0,9,6,2] [] [] t172876 = true := by
  decide +kernel
def t172875 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172875_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,11,0,9,6,2] [12] [] t172875 = true := by
  decide +kernel
def t172874 : CertTree := (.conflictDup 3 6 7 9)
theorem t172874_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,0,12,9,6,2] [] [] t172874 = true := by
  decide +kernel
def t172873 : CertTree := (.branch false t194450 [(2,t194451),(7,t194452)])
theorem t172873_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,12,0,9,6,2] [] [] t172873 = true := by
  dsimp only [t172873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194450_ok,t194451_ok,t194452_ok]
  decide +kernel
def t172872 : CertTree := (.conflictDup 0 3 8 11)
theorem t172872_ok : checkTreeNode 12 85 13 [1,4,12,7,3,11,0,0,9,6,2] [] [] t172872 = true := by
  decide +kernel
def t172871 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t172871_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,0,0,9,6,2] [12] [] t172871 = true := by
  decide +kernel
def t172870 : CertTree := (.branch false t194447 [(2,t194448),(5,t194449)])
theorem t172870_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,12,9,11,6,2] [] [] t172870 = true := by
  dsimp only [t172870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194447_ok,t194448_ok,t194449_ok]
  decide +kernel
def t172869 : CertTree := (.branch false t194444 [(2,t194445),(6,t194446)])
theorem t172869_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,0,9,11,6,2] [] [] t172869 = true := by
  dsimp only [t172869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194444_ok,t194445_ok,t194446_ok]
  decide +kernel
def t172868 : CertTree := (.conflictDup 2 4 8 11)
theorem t172868_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,0,9,11,6,2] [] [] t172868 = true := by
  decide +kernel
def t172867 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172867_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,0,9,11,6,2] [12] [] t172867 = true := by
  decide +kernel
def t172866 : CertTree := (.conflictDup 6 8 8 11)
theorem t172866_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,11,9,12,6,2] [] [] t172866 = true := by
  decide +kernel
def t172865 : CertTree := (.branch false t194441 [(2,t194442),(8,t194443)])
theorem t172865_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,11,9,0,6,2] [] [] t172865 = true := by
  dsimp only [t172865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194441_ok,t194442_ok,t194443_ok]
  decide +kernel
def t172864 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t172864_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,11,9,0,6,2] [] [] t172864 = true := by
  decide +kernel
def t172863 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172863_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,11,9,0,6,2] [12] [] t172863 = true := by
  decide +kernel
def t172862 : CertTree := (.conflictDup 3 6 7 9)
theorem t172862_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,0,9,12,6,2] [] [] t172862 = true := by
  decide +kernel
def t172861 : CertTree := (.conflictDup 3 6 6 8)
theorem t172861_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,12,9,0,6,2] [] [] t172861 = true := by
  decide +kernel
def t172860 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t172860_ok : checkTreeNode 12 85 13 [1,4,12,7,3,11,0,9,0,6,2] [] [] t172860 = true := by
  decide +kernel
def t172859 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172859_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,0,9,0,6,2] [12] [] t172859 = true := by
  decide +kernel
def t172858 : CertTree := (.branch false t194438 [(2,t194439),(5,t194440)])
theorem t172858_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,9,12,11,6,2] [] [] t172858 = true := by
  dsimp only [t172858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194438_ok,t194439_ok,t194440_ok]
  decide +kernel
def t172857 : CertTree := (.branch false t194435 [(2,t194436),(7,t194437)])
theorem t172857_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,9,0,11,6,2] [] [] t172857 = true := by
  dsimp only [t172857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194435_ok,t194436_ok,t194437_ok]
  decide +kernel
def t172856 : CertTree := (.conflictDup 2 4 8 11)
theorem t172856_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,9,0,11,6,2] [] [] t172856 = true := by
  decide +kernel
def t172855 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172855_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,9,0,11,6,2] [12] [] t172855 = true := by
  decide +kernel
def t172854 : CertTree := (.conflictDup 6 8 8 11)
theorem t172854_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,9,11,12,6,2] [] [] t172854 = true := by
  decide +kernel
def t172853 : CertTree := (.branch false t194432 [(2,t194433),(8,t194434)])
theorem t172853_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,9,11,0,6,2] [] [] t172853 = true := by
  dsimp only [t172853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194432_ok,t194433_ok,t194434_ok]
  decide +kernel
def t172852 : CertTree := (.dual 5 [(1,p 0x2e52503c73143188)] [])
theorem t172852_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,9,11,0,6,2] [] [] t172852 = true := by
  decide +kernel
def t172851 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172851_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,9,11,0,6,2] [12] [] t172851 = true := by
  decide +kernel
def t172850 : CertTree := (.conflictDup 5 7 8 11)
theorem t172850_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,9,0,12,6,2] [] [] t172850 = true := by
  decide +kernel
def t172849 : CertTree := (.conflictDup 3 6 6 8)
theorem t172849_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,9,12,0,6,2] [] [] t172849 = true := by
  decide +kernel
def t172848 : CertTree := (.conflictDup 1 4 4 7)
theorem t172848_ok : checkTreeNode 12 85 13 [1,4,12,7,3,11,9,0,0,6,2] [] [] t172848 = true := by
  decide +kernel
def t172847 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t172847_ok : checkTreeNode 12 85 13 [1,4,0,7,3,11,9,0,0,6,2] [12] [] t172847 = true := by
  decide +kernel
def t138669 : CertTree := (.branch false t172940 [(2,t172941),(5,t172942)])
theorem t138669_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,7,11,9,6,2] [] [] t138669 = true := by
  dsimp only [t138669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172940_ok,t172941_ok,t172942_ok]
  decide +kernel
def t138668 : CertTree := (.branch false t172937 [(2,t172938),(7,t172939)])
theorem t138668_ok : checkTreeNode 12 85 12 [1,4,0,10,3,11,7,0,9,6,2] [] [] t138668 = true := by
  dsimp only [t138668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172937_ok,t172938_ok,t172939_ok]
  decide +kernel
def t138667 : CertTree := (.conflictDup 1 3 8 10)
theorem t138667_ok : checkTreeNode 12 85 12 [1,4,11,10,3,0,7,0,9,6,2] [] [] t138667 = true := by
  decide +kernel
def t138666 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138666_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,7,0,9,6,2] [11] [] t138666 = true := by
  decide +kernel
def t138665 : CertTree := (.conflictDup 5 7 8 10)
theorem t138665_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,7,9,11,6,2] [] [] t138665 = true := by
  decide +kernel
def t138664 : CertTree := (.branch false t172934 [(2,t172935),(8,t172936)])
theorem t138664_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,7,9,0,6,2] [] [] t138664 = true := by
  dsimp only [t138664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172934_ok,t172935_ok,t172936_ok]
  decide +kernel
def t138663 : CertTree := (.conflictDup 0 3 6 8)
theorem t138663_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,7,9,0,6,2] [] [] t138663 = true := by
  decide +kernel
def t138662 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138662_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,7,9,0,6,2] [11] [] t138662 = true := by
  decide +kernel
def t138661 : CertTree := (.branch false t172931 [(2,t172932),(5,t172933)])
theorem t138661_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,7,9,11,6,2] [] [] t138661 = true := by
  dsimp only [t138661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172931_ok,t172932_ok,t172933_ok]
  decide +kernel
def t138660 : CertTree := (.branch false t172928 [(2,t172929),(8,t172930)])
theorem t138660_ok : checkTreeNode 12 85 12 [1,4,0,10,3,11,7,9,0,6,2] [] [] t138660 = true := by
  dsimp only [t138660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172928_ok,t172929_ok,t172930_ok]
  decide +kernel
def t138659 : CertTree := (.conflictDup 0 3 6 8)
theorem t138659_ok : checkTreeNode 12 85 12 [1,4,11,10,3,0,7,9,0,6,2] [] [] t138659 = true := by
  decide +kernel
def t138658 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138658_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,7,9,0,6,2] [11] [] t138658 = true := by
  decide +kernel
def t138657 : CertTree := (.branch false t172925 [(3,t172926),(5,t172927)])
theorem t138657_ok : checkTreeNode 12 85 12 [1,4,10,0,3,0,7,9,11,6,2] [] [] t138657 = true := by
  dsimp only [t138657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172925_ok,t172926_ok,t172927_ok]
  decide +kernel
def t138656 : CertTree := (.conflictDup 1 3 4 6)
theorem t138656_ok : checkTreeNode 12 85 12 [1,4,10,0,3,11,7,9,0,6,2] [] [] t138656 = true := by
  decide +kernel
def t138655 : CertTree := (.conflictDup 1 3 3 5)
theorem t138655_ok : checkTreeNode 12 85 12 [1,4,10,11,3,0,7,9,0,6,2] [] [] t138655 = true := by
  decide +kernel
def t138654 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138654_ok : checkTreeNode 12 85 12 [1,4,10,0,3,0,7,9,0,6,2] [11] [] t138654 = true := by
  decide +kernel
def t138653 : CertTree := (.conflictDup 4 7 8 11)
theorem t138653_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,7,10,11,6,2] [] [] t138653 = true := by
  decide +kernel
def t138652 : CertTree := (.advance 4 6 t172924)
theorem t138652_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,7,10,0,6,2] [] [] t138652 = true := by
  dsimp only [t138652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172924_ok]
  decide +kernel
def t138651 : CertTree := (.conflictDup 0 3 5 7)
theorem t138651_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,7,10,0,6,2] [] [] t138651 = true := by
  decide +kernel
def t138650 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138650_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,7,10,0,6,2] [11] [] t138650 = true := by
  decide +kernel
def t138649 : CertTree := (.conflictDup 4 7 8 11)
theorem t138649_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,7,0,11,6,2] [] [] t138649 = true := by
  decide +kernel
def t138648 : CertTree := (.advance 4 6 t172923)
theorem t138648_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,7,11,0,6,2] [] [] t138648 = true := by
  dsimp only [t138648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172923_ok]
  decide +kernel
def t138647 : CertTree := (.conflictDup 0 3 5 7)
theorem t138647_ok : checkTreeNode 12 85 12 [1,4,11,10,3,9,7,0,0,6,2] [] [] t138647 = true := by
  decide +kernel
def t138646 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t138646_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,7,0,0,6,2] [11] [] t138646 = true := by
  decide +kernel
def t138645 : CertTree := (.conflictDup 4 7 8 11)
theorem t138645_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,7,0,11,6,2] [] [] t138645 = true := by
  decide +kernel
def t138644 : CertTree := (.advance 4 6 t172922)
theorem t138644_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,7,11,0,6,2] [] [] t138644 = true := by
  dsimp only [t138644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172922_ok]
  decide +kernel
def t138643 : CertTree := (.conflictDup 1 3 3 5)
theorem t138643_ok : checkTreeNode 12 85 12 [1,4,10,11,3,9,7,0,0,6,2] [] [] t138643 = true := by
  decide +kernel
def t138642 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t138642_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,7,0,0,6,2] [11] [] t138642 = true := by
  decide +kernel
def t138641 : CertTree := (.conflictDup 6 8 8 11)
theorem t138641_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,7,11,10,6,2] [] [] t138641 = true := by
  decide +kernel
def t138640 : CertTree := (.conflictDup 5 7 8 11)
theorem t138640_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,7,0,10,6,2] [] [] t138640 = true := by
  decide +kernel
def t138639 : CertTree := (.conflictDup 0 3 8 10)
theorem t138639_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,7,0,10,6,2] [] [] t138639 = true := by
  decide +kernel
def t138638 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138638_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,7,0,10,6,2] [11] [] t138638 = true := by
  decide +kernel
def t138637 : CertTree := (.conflictDup 6 8 8 10)
theorem t138637_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,7,10,11,6,2] [] [] t138637 = true := by
  decide +kernel
def t138636 : CertTree := (.advance 3 5 t172921)
theorem t138636_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,7,10,0,6,2] [] [] t138636 = true := by
  dsimp only [t138636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172921_ok]
  decide +kernel
def t138635 : CertTree := (.advance 3 5 t172920)
theorem t138635_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,7,10,0,6,2] [] [] t138635 = true := by
  dsimp only [t138635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172920_ok]
  decide +kernel
def t138634 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138634_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,7,10,0,6,2] [11] [] t138634 = true := by
  decide +kernel
def t138633 : CertTree := (.conflictDup 5 7 8 10)
theorem t138633_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,7,0,11,6,2] [] [] t138633 = true := by
  decide +kernel
def t138632 : CertTree := (.advance 3 5 t172919)
theorem t138632_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,7,11,0,6,2] [] [] t138632 = true := by
  dsimp only [t138632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172919_ok]
  decide +kernel
def t138631 : CertTree := (.conflictDup 2 4 4 7)
theorem t138631_ok : checkTreeNode 12 85 12 [1,4,11,9,3,10,7,0,0,6,2] [] [] t138631 = true := by
  decide +kernel
def t138630 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t138630_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,7,0,0,6,2] [11] [] t138630 = true := by
  decide +kernel
def t138629 : CertTree := (.conflictDup 6 8 8 11)
theorem t138629_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,7,11,10,6,2] [] [] t138629 = true := by
  decide +kernel
def t138628 : CertTree := (.conflictDup 5 7 8 11)
theorem t138628_ok : checkTreeNode 12 85 12 [1,4,9,0,3,11,7,0,10,6,2] [] [] t138628 = true := by
  decide +kernel
def t138627 : CertTree := (.conflictDup 0 3 3 5)
theorem t138627_ok : checkTreeNode 12 85 12 [1,4,9,11,3,0,7,0,10,6,2] [] [] t138627 = true := by
  decide +kernel
def t138626 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t138626_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,7,0,10,6,2] [11] [] t138626 = true := by
  decide +kernel
def t138625 : CertTree := (.conflictDup 6 8 8 10)
theorem t138625_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,7,10,11,6,2] [] [] t138625 = true := by
  decide +kernel
def t138624 : CertTree := (.conflictDup 0 3 4 6)
theorem t138624_ok : checkTreeNode 12 85 12 [1,4,9,0,3,11,7,10,0,6,2] [] [] t138624 = true := by
  decide +kernel
def t138623 : CertTree := (.conflictDup 0 3 3 5)
theorem t138623_ok : checkTreeNode 12 85 12 [1,4,9,11,3,0,7,10,0,6,2] [] [] t138623 = true := by
  decide +kernel
def t138622 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138622_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,7,10,0,6,2] [11] [] t138622 = true := by
  decide +kernel
def t138621 : CertTree := (.branch false t172915 [(2,t172916),(3,t172917),(6,t172918)])
theorem t138621_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,0,11,9,6,2] [] [] t138621 = true := by
  dsimp only [t138621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172915_ok,t172916_ok,t172917_ok,t172918_ok]
  decide +kernel
def t138620 : CertTree := (.branch false t172911 [(2,t172912),(3,t172913),(7,t172914)])
theorem t138620_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,11,0,9,6,2] [] [] t138620 = true := by
  dsimp only [t138620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172911_ok,t172912_ok,t172913_ok,t172914_ok]
  decide +kernel
def t138619 : CertTree := (.branch false t172907 [(2,t172908),(6,t172909),(7,t172910)])
theorem t138619_ok : checkTreeNode 12 85 12 [1,4,0,11,3,7,0,0,9,6,2] [] [] t138619 = true := by
  dsimp only [t138619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172907_ok,t172908_ok,t172909_ok,t172910_ok]
  decide +kernel
def t138618 : CertTree := (.conflictDup 1 3 8 10)
theorem t138618_ok : checkTreeNode 12 85 12 [1,4,11,0,3,7,0,0,9,6,2] [] [] t138618 = true := by
  decide +kernel
def t138617 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t138617_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,0,0,9,6,2] [11] [] t138617 = true := by
  decide +kernel
def t138616 : CertTree := (.branch false t172903 [(2,t172904),(3,t172905),(6,t172906)])
theorem t138616_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,0,9,11,6,2] [] [] t138616 = true := by
  dsimp only [t138616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172903_ok,t172904_ok,t172905_ok,t172906_ok]
  decide +kernel
def t138615 : CertTree := (.branch false t172899 [(2,t172900),(3,t172901),(8,t172902)])
theorem t138615_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,11,9,0,6,2] [] [] t138615 = true := by
  dsimp only [t138615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172899_ok,t172900_ok,t172901_ok,t172902_ok]
  decide +kernel
def t138614 : CertTree := (.branch false t172895 [(2,t172896),(6,t172897),(8,t172898)])
theorem t138614_ok : checkTreeNode 12 85 12 [1,4,0,11,3,7,0,9,0,6,2] [] [] t138614 = true := by
  dsimp only [t138614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172895_ok,t172896_ok,t172897_ok,t172898_ok]
  decide +kernel
def t138613 : CertTree := (.branch false t172891 [(3,t172892),(6,t172893),(8,t172894)])
theorem t138613_ok : checkTreeNode 12 85 12 [1,4,11,0,3,7,0,9,0,6,2] [] [] t138613 = true := by
  dsimp only [t138613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172891_ok,t172892_ok,t172893_ok,t172894_ok]
  decide +kernel
def t138612 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138612_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,0,9,0,6,2] [11] [] t138612 = true := by
  decide +kernel
def t138611 : CertTree := (.conflictDup 4 7 8 11)
theorem t138611_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,9,0,11,6,2] [] [] t138611 = true := by
  decide +kernel
def t138610 : CertTree := (.branch false t172887 [(2,t172888),(3,t172889),(8,t172890)])
theorem t138610_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,9,11,0,6,2] [] [] t138610 = true := by
  dsimp only [t138610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172887_ok,t172888_ok,t172889_ok,t172890_ok]
  decide +kernel
def t138609 : CertTree := (.branch false t172883 [(2,t172884),(7,t172885),(8,t172886)])
theorem t138609_ok : checkTreeNode 12 85 12 [1,4,0,11,3,7,9,0,0,6,2] [] [] t138609 = true := by
  dsimp only [t138609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172883_ok,t172884_ok,t172885_ok,t172886_ok]
  decide +kernel
def t138608 : CertTree := (.conflictDup 0 3 5 7)
theorem t138608_ok : checkTreeNode 12 85 12 [1,4,11,0,3,7,9,0,0,6,2] [] [] t138608 = true := by
  decide +kernel
def t138607 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t138607_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,9,0,0,6,2] [11] [] t138607 = true := by
  decide +kernel
def t138606 : CertTree := (.branch false t172879 [(2,t172880),(5,t172881),(6,t172882)])
theorem t138606_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,0,11,9,6,2] [] [] t138606 = true := by
  dsimp only [t138606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172879_ok,t172880_ok,t172881_ok,t172882_ok]
  decide +kernel
def t138605 : CertTree := (.branch false t172875 [(2,t172876),(5,t172877),(7,t172878)])
theorem t138605_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,11,0,9,6,2] [] [] t138605 = true := by
  dsimp only [t138605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172875_ok,t172876_ok,t172877_ok,t172878_ok]
  decide +kernel
def t138604 : CertTree := (.branch false t172871 [(2,t172872),(6,t172873),(7,t172874)])
theorem t138604_ok : checkTreeNode 12 85 12 [1,4,0,7,3,11,0,0,9,6,2] [] [] t138604 = true := by
  dsimp only [t138604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172871_ok,t172872_ok,t172873_ok,t172874_ok]
  decide +kernel
def t138603 : CertTree := (.conflictDup 1 3 8 10)
theorem t138603_ok : checkTreeNode 12 85 12 [1,4,11,7,3,0,0,0,9,6,2] [] [] t138603 = true := by
  decide +kernel
def t138602 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t138602_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,0,0,9,6,2] [11] [] t138602 = true := by
  decide +kernel
def t138601 : CertTree := (.branch false t172867 [(2,t172868),(5,t172869),(6,t172870)])
theorem t138601_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,0,9,11,6,2] [] [] t138601 = true := by
  dsimp only [t138601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172867_ok,t172868_ok,t172869_ok,t172870_ok]
  decide +kernel
def t138600 : CertTree := (.branch false t172863 [(2,t172864),(5,t172865),(8,t172866)])
theorem t138600_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,11,9,0,6,2] [] [] t138600 = true := by
  dsimp only [t138600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172863_ok,t172864_ok,t172865_ok,t172866_ok]
  decide +kernel
def t138599 : CertTree := (.branch false t172859 [(2,t172860),(6,t172861),(8,t172862)])
theorem t138599_ok : checkTreeNode 12 85 12 [1,4,0,7,3,11,0,9,0,6,2] [] [] t138599 = true := by
  dsimp only [t138599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172859_ok,t172860_ok,t172861_ok,t172862_ok]
  decide +kernel
def t138598 : CertTree := (.dual 10001 [(241,p 0x172d282688e62873103986),(964,p 0xb9694134473143188),(60,p 0xb9494134473143188),(181,p 0xb9294114473143188),(120,p 0xb4a489e318a),(121,p 0x252922398c)] [])
theorem t138598_ok : checkTreeNode 12 85 12 [1,4,11,7,3,0,0,9,0,6,2] [] [] t138598 = true := by
  decide +kernel
def t138597 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138597_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,0,9,0,6,2] [11] [] t138597 = true := by
  decide +kernel
def t138596 : CertTree := (.branch false t172855 [(2,t172856),(5,t172857),(7,t172858)])
theorem t138596_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,9,0,11,6,2] [] [] t138596 = true := by
  dsimp only [t138596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172855_ok,t172856_ok,t172857_ok,t172858_ok]
  decide +kernel
def t138595 : CertTree := (.branch false t172851 [(2,t172852),(5,t172853),(8,t172854)])
theorem t138595_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,9,11,0,6,2] [] [] t138595 = true := by
  dsimp only [t138595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172851_ok,t172852_ok,t172853_ok,t172854_ok]
  decide +kernel
def t138594 : CertTree := (.branch false t172847 [(2,t172848),(7,t172849),(8,t172850)])
theorem t138594_ok : checkTreeNode 12 85 12 [1,4,0,7,3,11,9,0,0,6,2] [] [] t138594 = true := by
  dsimp only [t138594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172847_ok,t172848_ok,t172849_ok,t172850_ok]
  decide +kernel
def t138593 : CertTree := (.dual 11 [(1,p 0xbae420e3c73143988),(1,p 0xbaa420e3c73143188)] [])
theorem t138593_ok : checkTreeNode 12 85 12 [1,4,11,7,3,0,9,0,0,6,2] [] [] t138593 = true := by
  decide +kernel
def t138592 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138592_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,9,0,0,6,2] [11] [] t138592 = true := by
  decide +kernel
def t99947 : CertTree := (.conflictDup 6 8 8 11)
theorem t99947_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,10,9,6,2] [] [] t99947 = true := by
  decide +kernel
def t99946 : CertTree := (.conflictDup 5 7 8 11)
theorem t99946_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,7,0,9,6,2] [] [] t99946 = true := by
  decide +kernel
def t99945 : CertTree := (.branch false t138666 [(2,t138667),(5,t138668),(7,t138669)])
theorem t99945_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,7,0,9,6,2] [] [] t99945 = true := by
  dsimp only [t99945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138666_ok,t138667_ok,t138668_ok,t138669_ok]
  decide +kernel
def t99944 : CertTree := (.conflictDup 0 3 8 10)
theorem t99944_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,7,0,9,6,2] [] [] t99944 = true := by
  decide +kernel
def t99943 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t99943_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,0,9,6,2] [10] [] t99943 = true := by
  decide +kernel
def t99942 : CertTree := (.conflictDup 6 8 8 10)
theorem t99942_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,9,10,6,2] [] [] t99942 = true := by
  decide +kernel
def t99941 : CertTree := (.branch false t138662 [(2,t138663),(3,t138664),(8,t138665)])
theorem t99941_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,7,9,0,6,2] [] [] t99941 = true := by
  dsimp only [t99941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138662_ok,t138663_ok,t138664_ok,t138665_ok]
  decide +kernel
def t99940 : CertTree := (.branch false t138658 [(2,t138659),(5,t138660),(8,t138661)])
theorem t99940_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,7,9,0,6,2] [] [] t99940 = true := by
  dsimp only [t99940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138658_ok,t138659_ok,t138660_ok,t138661_ok]
  decide +kernel
def t99939 : CertTree := (.branch false t138654 [(3,t138655),(5,t138656),(8,t138657)])
theorem t99939_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,7,9,0,6,2] [] [] t99939 = true := by
  dsimp only [t99939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138654_ok,t138655_ok,t138656_ok,t138657_ok]
  decide +kernel
def t99938 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99938_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,9,0,6,2] [10] [] t99938 = true := by
  decide +kernel
def t99937 : CertTree := (.conflictDup 5 7 8 10)
theorem t99937_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,7,0,10,6,2] [] [] t99937 = true := by
  decide +kernel
def t99936 : CertTree := (.branch false t138650 [(2,t138651),(3,t138652),(8,t138653)])
theorem t99936_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,7,10,0,6,2] [] [] t99936 = true := by
  dsimp only [t99936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138650_ok,t138651_ok,t138652_ok,t138653_ok]
  decide +kernel
def t99935 : CertTree := (.branch false t138646 [(2,t138647),(7,t138648),(8,t138649)])
theorem t99935_ok : checkTreeNode 12 85 11 [1,4,0,10,3,9,7,0,0,6,2] [] [] t99935 = true := by
  dsimp only [t99935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138646_ok,t138647_ok,t138648_ok,t138649_ok]
  decide +kernel
def t99934 : CertTree := (.branch false t138642 [(3,t138643),(7,t138644),(8,t138645)])
theorem t99934_ok : checkTreeNode 12 85 11 [1,4,10,0,3,9,7,0,0,6,2] [] [] t99934 = true := by
  dsimp only [t99934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138642_ok,t138643_ok,t138644_ok,t138645_ok]
  decide +kernel
def t99933 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t99933_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,7,0,0,6,2] [10] [] t99933 = true := by
  decide +kernel
def t99932 : CertTree := (.branch false t138638 [(2,t138639),(5,t138640),(7,t138641)])
theorem t99932_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,7,0,10,6,2] [] [] t99932 = true := by
  dsimp only [t99932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138638_ok,t138639_ok,t138640_ok,t138641_ok]
  decide +kernel
def t99931 : CertTree := (.branch false t138634 [(2,t138635),(5,t138636),(8,t138637)])
theorem t99931_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,7,10,0,6,2] [] [] t99931 = true := by
  dsimp only [t99931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138634_ok,t138635_ok,t138636_ok,t138637_ok]
  decide +kernel
def t99930 : CertTree := (.branch false t138630 [(2,t138631),(7,t138632),(8,t138633)])
theorem t99930_ok : checkTreeNode 12 85 11 [1,4,0,9,3,10,7,0,0,6,2] [] [] t99930 = true := by
  dsimp only [t99930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138630_ok,t138631_ok,t138632_ok,t138633_ok]
  decide +kernel
def t99929 : CertTree := (.dual 11 [(1,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t99929_ok : checkTreeNode 12 85 11 [1,4,10,9,3,0,7,0,0,6,2] [] [] t99929 = true := by
  decide +kernel
def t99928 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t99928_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,7,0,0,6,2] [10] [] t99928 = true := by
  decide +kernel
def t99927 : CertTree := (.branch false t138626 [(3,t138627),(5,t138628),(7,t138629)])
theorem t99927_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,7,0,10,6,2] [] [] t99927 = true := by
  dsimp only [t99927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138626_ok,t138627_ok,t138628_ok,t138629_ok]
  decide +kernel
def t99926 : CertTree := (.branch false t138622 [(3,t138623),(5,t138624),(8,t138625)])
theorem t99926_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,7,10,0,6,2] [] [] t99926 = true := by
  dsimp only [t99926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138622_ok,t138623_ok,t138624_ok,t138625_ok]
  decide +kernel
def t99925 : CertTree := (.conflictDup 1 3 4 6)
theorem t99925_ok : checkTreeNode 12 85 11 [1,4,9,0,3,10,7,0,0,6,2] [] [] t99925 = true := by
  decide +kernel
def t99924 : CertTree := (.conflictDup 1 3 3 5)
theorem t99924_ok : checkTreeNode 12 85 11 [1,4,9,10,3,0,7,0,0,6,2] [] [] t99924 = true := by
  decide +kernel
def t99923 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t99923_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,7,0,0,6,2] [10] [] t99923 = true := by
  decide +kernel
def t99922 : CertTree := (.branch false t138617 [(2,t138618),(3,t138619),(6,t138620),(7,t138621)])
theorem t99922_ok : checkTreeNode 12 85 11 [1,4,0,0,3,7,0,0,9,6,2] [] [] t99922 = true := by
  dsimp only [t99922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138617_ok,t138618_ok,t138619_ok,t138620_ok,t138621_ok]
  decide +kernel
def t99921 : CertTree := (.branch false t138612 [(2,t138613),(3,t138614),(6,t138615),(8,t138616)])
theorem t99921_ok : checkTreeNode 12 85 11 [1,4,0,0,3,7,0,9,0,6,2] [] [] t99921 = true := by
  dsimp only [t99921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138612_ok,t138613_ok,t138614_ok,t138615_ok,t138616_ok]
  decide +kernel
def t99920 : CertTree := (.branch false t138607 [(2,t138608),(3,t138609),(7,t138610),(8,t138611)])
theorem t99920_ok : checkTreeNode 12 85 11 [1,4,0,0,3,7,9,0,0,6,2] [] [] t99920 = true := by
  dsimp only [t99920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138607_ok,t138608_ok,t138609_ok,t138610_ok,t138611_ok]
  decide +kernel
def t99919 : CertTree := (.branch false t138602 [(2,t138603),(5,t138604),(6,t138605),(7,t138606)])
theorem t99919_ok : checkTreeNode 12 85 11 [1,4,0,7,3,0,0,0,9,6,2] [] [] t99919 = true := by
  dsimp only [t99919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138602_ok,t138603_ok,t138604_ok,t138605_ok,t138606_ok]
  decide +kernel
def t99918 : CertTree := (.branch false t138597 [(2,t138598),(5,t138599),(6,t138600),(8,t138601)])
theorem t99918_ok : checkTreeNode 12 85 11 [1,4,0,7,3,0,0,9,0,6,2] [] [] t99918 = true := by
  dsimp only [t99918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138597_ok,t138598_ok,t138599_ok,t138600_ok,t138601_ok]
  decide +kernel
def t99917 : CertTree := (.branch false t138592 [(2,t138593),(5,t138594),(7,t138595),(8,t138596)])
theorem t99917_ok : checkTreeNode 12 85 11 [1,4,0,7,3,0,9,0,0,6,2] [] [] t99917 = true := by
  dsimp only [t99917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138592_ok,t138593_ok,t138594_ok,t138595_ok,t138596_ok]
  decide +kernel
def t62024 : CertTree := (.branch false t99943 [(2,t99944),(3,t99945),(5,t99946),(7,t99947)])
theorem t62024_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,0,9,6,2] [] [] t62024 = true := by
  dsimp only [t62024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99943_ok,t99944_ok,t99945_ok,t99946_ok,t99947_ok]
  decide +kernel
def t62023 : CertTree := (.branch false t99938 [(2,t99939),(3,t99940),(5,t99941),(8,t99942)])
theorem t62023_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,9,0,6,2] [] [] t62023 = true := by
  dsimp only [t62023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99938_ok,t99939_ok,t99940_ok,t99941_ok,t99942_ok]
  decide +kernel
def t62022 : CertTree := (.branch false t99933 [(2,t99934),(3,t99935),(7,t99936),(8,t99937)])
theorem t62022_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,7,0,0,6,2] [] [] t62022 = true := by
  dsimp only [t62022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99933_ok,t99934_ok,t99935_ok,t99936_ok,t99937_ok]
  decide +kernel
def t62021 : CertTree := (.branch false t99928 [(2,t99929),(5,t99930),(7,t99931),(8,t99932)])
theorem t62021_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,7,0,0,6,2] [] [] t62021 = true := by
  dsimp only [t62021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99928_ok,t99929_ok,t99930_ok,t99931_ok,t99932_ok]
  decide +kernel
def t62020 : CertTree := (.branch false t99923 [(3,t99924),(5,t99925),(7,t99926),(8,t99927)])
theorem t62020_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,7,0,0,6,2] [] [] t62020 = true := by
  dsimp only [t62020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99923_ok,t99924_ok,t99925_ok,t99926_ok,t99927_ok]
  decide +kernel
def t62019 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t62019_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,0,0,6,2] [9] [] t62019 = true := by
  decide +kernel
def t62018 : CertTree := (.advance 4 6 t99922)
theorem t62018_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,0,9,6,2] [] [] t62018 = true := by
  dsimp only [t62018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99922_ok]
  decide +kernel
def t62017 : CertTree := (.advance 4 6 t99921)
theorem t62017_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,9,0,6,2] [] [] t62017 = true := by
  dsimp only [t62017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99921_ok]
  decide +kernel
def t62016 : CertTree := (.advance 4 6 t99920)
theorem t62016_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,9,0,0,6,2] [] [] t62016 = true := by
  dsimp only [t62016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99920_ok]
  decide +kernel
def t62015 : CertTree := (.dual 1 [(1,p 0x1344739c18c6)] [])
theorem t62015_ok : checkTreeNode 12 85 10 [1,4,0,9,3,7,0,0,0,6,2] [] [] t62015 = true := by
  decide +kernel
def t62014 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t62014_ok : checkTreeNode 12 85 10 [1,4,9,0,3,7,0,0,0,6,2] [] [] t62014 = true := by
  decide +kernel
def t62013 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t62013_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,0,0,6,2] [9] [] t62013 = true := by
  decide +kernel
def t62012 : CertTree := (.advance 3 5 t99919)
theorem t62012_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,0,0,9,6,2] [] [] t62012 = true := by
  dsimp only [t62012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99919_ok]
  decide +kernel
def t62011 : CertTree := (.advance 3 5 t99918)
theorem t62011_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,0,9,0,6,2] [] [] t62011 = true := by
  dsimp only [t62011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99918_ok]
  decide +kernel
def t62010 : CertTree := (.advance 3 5 t99917)
theorem t62010_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,9,0,0,6,2] [] [] t62010 = true := by
  dsimp only [t62010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99917_ok]
  decide +kernel
def t62009 : CertTree := (.dual 1 [(1,p 0x1344739c18c6)] [])
theorem t62009_ok : checkTreeNode 12 85 10 [1,4,0,7,3,9,0,0,0,6,2] [] [] t62009 = true := by
  decide +kernel
def t62008 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t62008_ok : checkTreeNode 12 85 10 [1,4,9,7,3,0,0,0,0,6,2] [] [] t62008 = true := by
  decide +kernel
def t62007 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t62007_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,0,0,0,6,2] [9] [] t62007 = true := by
  decide +kernel
def t32943 : CertTree := (.branch false t62019 [(2,t62020),(3,t62021),(5,t62022),(7,t62023),(8,t62024)])
theorem t32943_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,7,0,0,6,2] [] [] t32943 = true := by
  dsimp only [t32943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62019_ok,t62020_ok,t62021_ok,t62022_ok,t62023_ok,t62024_ok]
  decide +kernel
def t32942 : CertTree := (.branch false t62013 [(2,t62014),(3,t62015),(6,t62016),(7,t62017),(8,t62018)])
theorem t32942_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,0,0,0,6,2] [] [] t32942 = true := by
  dsimp only [t32942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62013_ok,t62014_ok,t62015_ok,t62016_ok,t62017_ok,t62018_ok]
  decide +kernel
def t32941 : CertTree := (.branch false t62007 [(2,t62008),(5,t62009),(6,t62010),(7,t62011),(8,t62012)])
theorem t32941_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,0,0,0,6,2] [] [] t32941 = true := by
  dsimp only [t32941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62007_ok,t62008_ok,t62009_ok,t62010_ok,t62011_ok,t62012_ok]
  decide +kernel
def t16484 : CertTree := (.advance 9 11 t32943)
theorem t16484_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,7,0,0,6,2] [] [] t16484 = true := by
  dsimp only [t16484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32943_ok]
  decide +kernel
def t16483 : CertTree := (.advance 9 11 t32942)
theorem t16483_ok : checkTreeNode 12 85 8 [1,4,0,0,3,7,0,0,0,6,2] [] [] t16483 = true := by
  dsimp only [t16483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32942_ok]
  decide +kernel
def t16482 : CertTree := (.advance 9 11 t32941)
theorem t16482_ok : checkTreeNode 12 85 8 [1,4,0,7,3,0,0,0,0,6,2] [] [] t16482 = true := by
  dsimp only [t16482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32941_ok]
  decide +kernel
end Pure12L85
