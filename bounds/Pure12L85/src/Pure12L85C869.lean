import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198477 : CertTree := (.conflictDup 5 8 8 11)
theorem t198477_ok : checkTreeNode 12 85 14 [1,10,0,7,9,6,8,4,13,3,2] [] [] t198477 = true := by
  decide +kernel
def t198476 : CertTree := (.conflictDup 1 3 4 7)
theorem t198476_ok : checkTreeNode 12 85 14 [1,10,13,7,9,6,8,4,0,3,2] [] [] t198476 = true := by
  decide +kernel
def t198475 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198475_ok : checkTreeNode 12 85 14 [1,10,0,7,9,6,8,4,0,3,2] [13] [] t198475 = true := by
  decide +kernel
def t198474 : CertTree := (.conflictDup 5 8 8 11)
theorem t198474_ok : checkTreeNode 12 85 14 [1,10,9,7,0,6,8,4,13,3,2] [] [] t198474 = true := by
  decide +kernel
def t198473 : CertTree := (.conflictDup 0 4 4 7)
theorem t198473_ok : checkTreeNode 12 85 14 [1,10,9,7,13,6,8,4,0,3,2] [] [] t198473 = true := by
  decide +kernel
def t198472 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198472_ok : checkTreeNode 12 85 14 [1,10,9,7,0,6,8,4,0,3,2] [13] [] t198472 = true := by
  decide +kernel
def t198471 : CertTree := (.conflictDup 1 3 8 11)
theorem t198471_ok : checkTreeNode 12 85 14 [1,7,11,12,9,6,10,4,13,3,2] [] [] t198471 = true := by
  decide +kernel
def t198470 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t198470_ok : checkTreeNode 12 85 14 [1,7,11,12,9,6,10,4,0,3,2] [13] [] t198470 = true := by
  decide +kernel
def t198469 : CertTree := (.conflictDup 3 5 8 11)
theorem t198469_ok : checkTreeNode 12 85 14 [1,9,0,12,6,8,7,4,13,3,2] [] [] t198469 = true := by
  decide +kernel
def t198468 : CertTree := (.conflictDup 2 4 4 8)
theorem t198468_ok : checkTreeNode 12 85 14 [1,9,13,12,6,8,7,4,0,3,2] [] [] t198468 = true := by
  decide +kernel
def t198467 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198467_ok : checkTreeNode 12 85 14 [1,9,0,12,6,8,7,4,0,3,2] [13] [] t198467 = true := by
  decide +kernel
def t198466 : CertTree := (.conflictDup 4 6 8 11)
theorem t198466_ok : checkTreeNode 12 85 14 [1,9,0,8,6,12,7,4,13,3,2] [] [] t198466 = true := by
  decide +kernel
def t198465 : CertTree := (.conflictDup 0 3 5 8)
theorem t198465_ok : checkTreeNode 12 85 14 [1,9,13,8,6,12,7,4,0,3,2] [] [] t198465 = true := by
  decide +kernel
def t198464 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198464_ok : checkTreeNode 12 85 14 [1,9,0,8,6,12,7,4,0,3,2] [13] [] t198464 = true := by
  decide +kernel
def t198463 : CertTree := (.conflictDup 0 3 7 11)
theorem t198463_ok : checkTreeNode 12 85 14 [1,9,12,8,6,0,7,4,13,3,2] [] [] t198463 = true := by
  decide +kernel
def t198462 : CertTree := (.conflictDup 2 4 5 7)
theorem t198462_ok : checkTreeNode 12 85 14 [1,9,12,8,6,13,7,4,0,3,2] [] [] t198462 = true := by
  decide +kernel
def t198461 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198461_ok : checkTreeNode 12 85 14 [1,9,12,8,6,0,7,4,0,3,2] [13] [] t198461 = true := by
  decide +kernel
def t198460 : CertTree := (.conflictDup 3 5 8 11)
theorem t198460_ok : checkTreeNode 12 85 14 [1,8,0,12,6,10,7,4,13,3,2] [] [] t198460 = true := by
  decide +kernel
def t198459 : CertTree := (.conflictDup 1 3 5 8)
theorem t198459_ok : checkTreeNode 12 85 14 [1,8,13,12,6,10,7,4,0,3,2] [] [] t198459 = true := by
  decide +kernel
def t198458 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198458_ok : checkTreeNode 12 85 14 [1,8,0,12,6,10,7,4,0,3,2] [13] [] t198458 = true := by
  decide +kernel
def t198457 : CertTree := (.conflictDup 4 6 8 11)
theorem t198457_ok : checkTreeNode 12 85 14 [1,8,0,10,6,12,7,4,13,3,2] [] [] t198457 = true := by
  decide +kernel
def t198456 : CertTree := (.conflictDup 2 4 5 8)
theorem t198456_ok : checkTreeNode 12 85 14 [1,8,13,10,6,12,7,4,0,3,2] [] [] t198456 = true := by
  decide +kernel
def t198455 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198455_ok : checkTreeNode 12 85 14 [1,8,0,10,6,12,7,4,0,3,2] [13] [] t198455 = true := by
  decide +kernel
def t198454 : CertTree := (.conflictDup 3 5 8 10)
theorem t198454_ok : checkTreeNode 12 85 14 [1,8,12,10,6,0,7,4,13,3,2] [] [] t198454 = true := by
  decide +kernel
def t198453 : CertTree := (.conflictDup 1 3 5 7)
theorem t198453_ok : checkTreeNode 12 85 14 [1,8,12,10,6,13,7,4,0,3,2] [] [] t198453 = true := by
  decide +kernel
def t198452 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198452_ok : checkTreeNode 12 85 14 [1,8,12,10,6,0,7,4,0,3,2] [13] [] t198452 = true := by
  decide +kernel
def t179466 : CertTree := (.branch false t198475 [(2,t198476),(8,t198477)])
theorem t179466_ok : checkTreeNode 12 85 13 [1,10,0,7,9,6,8,4,0,3,2] [] [] t179466 = true := by
  dsimp only [t179466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198475_ok,t198476_ok,t198477_ok]
  decide +kernel
def t179465 : CertTree := (.branch false t198472 [(4,t198473),(8,t198474)])
theorem t179465_ok : checkTreeNode 12 85 13 [1,10,9,7,0,6,8,4,0,3,2] [] [] t179465 = true := by
  dsimp only [t179465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198472_ok,t198473_ok,t198474_ok]
  decide +kernel
def t179464 : CertTree := (.conflictDup 3 5 8 10)
theorem t179464_ok : checkTreeNode 12 85 13 [1,10,9,7,8,6,0,4,12,3,2] [] [] t179464 = true := by
  decide +kernel
def t179463 : CertTree := (.conflictDup 2 4 6 8)
theorem t179463_ok : checkTreeNode 12 85 13 [1,10,9,7,8,6,12,4,0,3,2] [] [] t179463 = true := by
  decide +kernel
def t179462 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179462_ok : checkTreeNode 12 85 13 [1,10,9,7,8,6,0,4,0,3,2] [12] [] t179462 = true := by
  decide +kernel
def t179461 : CertTree := (.conflictDup 4 6 8 11)
theorem t179461_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,10,4,12,3,2] [] [] t179461 = true := by
  decide +kernel
def t179460 : CertTree := (.conflictDup 1 3 5 8)
theorem t179460_ok : checkTreeNode 12 85 13 [1,8,12,7,11,6,10,4,0,3,2] [] [] t179460 = true := by
  decide +kernel
def t179459 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179459_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,10,4,0,3,2] [12] [] t179459 = true := by
  decide +kernel
def t179458 : CertTree := (.conflictDup 3 5 8 11)
theorem t179458_ok : checkTreeNode 12 85 13 [1,8,11,7,10,6,0,4,12,3,2] [] [] t179458 = true := by
  decide +kernel
def t179457 : CertTree := (.conflictDup 4 6 6 8)
theorem t179457_ok : checkTreeNode 12 85 13 [1,8,11,7,10,6,12,4,0,3,2] [] [] t179457 = true := by
  decide +kernel
def t179456 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179456_ok : checkTreeNode 12 85 13 [1,8,11,7,10,6,0,4,0,3,2] [12] [] t179456 = true := by
  decide +kernel
def t179455 : CertTree := (.conflictDup 1 3 8 11)
theorem t179455_ok : checkTreeNode 12 85 13 [1,10,7,0,8,6,9,4,12,3,2] [] [] t179455 = true := by
  decide +kernel
def t179454 : CertTree := (.conflictDup 2 4 5 8)
theorem t179454_ok : checkTreeNode 12 85 13 [1,10,7,12,8,6,9,4,0,3,2] [] [] t179454 = true := by
  decide +kernel
def t179453 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179453_ok : checkTreeNode 12 85 13 [1,10,7,0,8,6,9,4,0,3,2] [12] [] t179453 = true := by
  decide +kernel
def t179452 : CertTree := (.conflictDup 0 3 8 11)
theorem t179452_ok : checkTreeNode 12 85 13 [1,9,7,11,8,6,0,4,12,3,2] [] [] t179452 = true := by
  decide +kernel
def t179451 : CertTree := (.conflictDup 1 3 6 8)
theorem t179451_ok : checkTreeNode 12 85 13 [1,9,7,11,8,6,12,4,0,3,2] [] [] t179451 = true := by
  decide +kernel
def t179450 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179450_ok : checkTreeNode 12 85 13 [1,9,7,11,8,6,0,4,0,3,2] [12] [] t179450 = true := by
  decide +kernel
def t179449 : CertTree := (.conflictDup 5 7 8 10)
theorem t179449_ok : checkTreeNode 12 85 13 [1,7,0,11,10,6,9,4,12,3,2] [] [] t179449 = true := by
  decide +kernel
def t179448 : CertTree := (.conflictDup 1 3 5 8)
theorem t179448_ok : checkTreeNode 12 85 13 [1,7,12,11,10,6,9,4,0,3,2] [] [] t179448 = true := by
  decide +kernel
def t179447 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179447_ok : checkTreeNode 12 85 13 [1,7,0,11,10,6,9,4,0,3,2] [12] [] t179447 = true := by
  decide +kernel
def t179446 : CertTree := (.conflictDup 4 6 8 11)
theorem t179446_ok : checkTreeNode 12 85 13 [1,7,0,10,11,6,9,4,12,3,2] [] [] t179446 = true := by
  decide +kernel
def t179445 : CertTree := (.conflictDup 1 3 5 8)
theorem t179445_ok : checkTreeNode 12 85 13 [1,7,12,10,11,6,9,4,0,3,2] [] [] t179445 = true := by
  decide +kernel
def t179444 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179444_ok : checkTreeNode 12 85 13 [1,7,0,10,11,6,9,4,0,3,2] [12] [] t179444 = true := by
  decide +kernel
def t179443 : CertTree := (.conflictDup 1 3 8 11)
theorem t179443_ok : checkTreeNode 12 85 13 [1,7,10,11,0,6,9,4,12,3,2] [] [] t179443 = true := by
  decide +kernel
def t179442 : CertTree := (.conflictDup 0 3 4 6)
theorem t179442_ok : checkTreeNode 12 85 13 [1,7,10,11,12,6,9,4,0,3,2] [] [] t179442 = true := by
  decide +kernel
def t179441 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t179441_ok : checkTreeNode 12 85 13 [1,7,10,11,0,6,9,4,0,3,2] [12] [] t179441 = true := by
  decide +kernel
def t179440 : CertTree := (.conflictDup 4 6 8 10)
theorem t179440_ok : checkTreeNode 12 85 13 [1,7,11,0,9,6,10,4,12,3,2] [] [] t179440 = true := by
  decide +kernel
def t179439 : CertTree := (.branch false t198470 [(8,t198471)])
theorem t179439_ok : checkTreeNode 12 85 13 [1,7,11,12,9,6,10,4,0,3,2] [] [] t179439 = true := by
  dsimp only [t179439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198470_ok,t198471_ok]
  decide +kernel
def t179438 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179438_ok : checkTreeNode 12 85 13 [1,7,11,0,9,6,10,4,0,3,2] [12] [] t179438 = true := by
  decide +kernel
def t179437 : CertTree := (.conflictDup 1 3 8 11)
theorem t179437_ok : checkTreeNode 12 85 13 [1,7,10,11,9,6,0,4,12,3,2] [] [] t179437 = true := by
  decide +kernel
def t179436 : CertTree := (.conflictDup 0 3 5 7)
theorem t179436_ok : checkTreeNode 12 85 13 [1,7,10,11,9,6,12,4,0,3,2] [] [] t179436 = true := by
  decide +kernel
def t179435 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179435_ok : checkTreeNode 12 85 13 [1,7,10,11,9,6,0,4,0,3,2] [12] [] t179435 = true := by
  decide +kernel
def t179434 : CertTree := (.conflictDup 5 7 8 11)
theorem t179434_ok : checkTreeNode 12 85 13 [1,7,0,9,10,6,11,4,12,3,2] [] [] t179434 = true := by
  decide +kernel
def t179433 : CertTree := (.conflictDup 2 4 5 8)
theorem t179433_ok : checkTreeNode 12 85 13 [1,7,12,9,10,6,11,4,0,3,2] [] [] t179433 = true := by
  decide +kernel
def t179432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179432_ok : checkTreeNode 12 85 13 [1,7,0,9,10,6,11,4,0,3,2] [12] [] t179432 = true := by
  decide +kernel
def t179431 : CertTree := (.conflictDup 5 7 8 10)
theorem t179431_ok : checkTreeNode 12 85 13 [1,9,0,0,6,8,7,4,12,3,2] [] [] t179431 = true := by
  decide +kernel
def t179430 : CertTree := (.branch false t198467 [(2,t198468),(8,t198469)])
theorem t179430_ok : checkTreeNode 12 85 13 [1,9,0,12,6,8,7,4,0,3,2] [] [] t179430 = true := by
  dsimp only [t179430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198467_ok,t198468_ok,t198469_ok]
  decide +kernel
def t179429 : CertTree := (.conflictDup 1 3 4 7)
theorem t179429_ok : checkTreeNode 12 85 13 [1,9,12,0,6,8,7,4,0,3,2] [] [] t179429 = true := by
  decide +kernel
def t179428 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t179428_ok : checkTreeNode 12 85 13 [1,9,0,0,6,8,7,4,0,3,2] [12] [] t179428 = true := by
  decide +kernel
def t179427 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t179427_ok : checkTreeNode 12 85 13 [1,9,0,8,6,0,7,4,12,3,2] [] [] t179427 = true := by
  decide +kernel
def t179426 : CertTree := (.branch false t198464 [(2,t198465),(8,t198466)])
theorem t179426_ok : checkTreeNode 12 85 13 [1,9,0,8,6,12,7,4,0,3,2] [] [] t179426 = true := by
  dsimp only [t179426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198464_ok,t198465_ok,t198466_ok]
  decide +kernel
def t179425 : CertTree := (.branch false t198461 [(5,t198462),(8,t198463)])
theorem t179425_ok : checkTreeNode 12 85 13 [1,9,12,8,6,0,7,4,0,3,2] [] [] t179425 = true := by
  dsimp only [t179425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198461_ok,t198462_ok,t198463_ok]
  decide +kernel
def t179424 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179424_ok : checkTreeNode 12 85 13 [1,9,0,8,6,0,7,4,0,3,2] [12] [] t179424 = true := by
  decide +kernel
def t179423 : CertTree := (.conflictDup 1 3 8 11)
theorem t179423_ok : checkTreeNode 12 85 13 [1,9,8,0,6,0,7,4,12,3,2] [] [] t179423 = true := by
  decide +kernel
def t179422 : CertTree := (.conflictDup 0 3 4 6)
theorem t179422_ok : checkTreeNode 12 85 13 [1,9,8,0,6,12,7,4,0,3,2] [] [] t179422 = true := by
  decide +kernel
def t179421 : CertTree := (.conflictDup 0 3 3 5)
theorem t179421_ok : checkTreeNode 12 85 13 [1,9,8,12,6,0,7,4,0,3,2] [] [] t179421 = true := by
  decide +kernel
def t179420 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179420_ok : checkTreeNode 12 85 13 [1,9,8,0,6,0,7,4,0,3,2] [12] [] t179420 = true := by
  decide +kernel
def t179419 : CertTree := (.conflictDup 5 7 8 11)
theorem t179419_ok : checkTreeNode 12 85 13 [1,8,0,0,6,10,7,4,12,3,2] [] [] t179419 = true := by
  decide +kernel
def t179418 : CertTree := (.branch false t198458 [(2,t198459),(8,t198460)])
theorem t179418_ok : checkTreeNode 12 85 13 [1,8,0,12,6,10,7,4,0,3,2] [] [] t179418 = true := by
  dsimp only [t179418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198458_ok,t198459_ok,t198460_ok]
  decide +kernel
def t179417 : CertTree := (.conflictDup 0 3 5 8)
theorem t179417_ok : checkTreeNode 12 85 13 [1,8,12,0,6,10,7,4,0,3,2] [] [] t179417 = true := by
  decide +kernel
def t179416 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t179416_ok : checkTreeNode 12 85 13 [1,8,0,0,6,10,7,4,0,3,2] [12] [] t179416 = true := by
  decide +kernel
def t179415 : CertTree := (.conflictDup 3 5 7 9)
theorem t179415_ok : checkTreeNode 12 85 13 [1,8,0,10,6,0,7,4,12,3,2] [] [] t179415 = true := by
  decide +kernel
def t179414 : CertTree := (.branch false t198455 [(2,t198456),(8,t198457)])
theorem t179414_ok : checkTreeNode 12 85 13 [1,8,0,10,6,12,7,4,0,3,2] [] [] t179414 = true := by
  dsimp only [t179414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198455_ok,t198456_ok,t198457_ok]
  decide +kernel
def t179413 : CertTree := (.branch false t198452 [(5,t198453),(8,t198454)])
theorem t179413_ok : checkTreeNode 12 85 13 [1,8,12,10,6,0,7,4,0,3,2] [] [] t179413 = true := by
  dsimp only [t179413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198452_ok,t198453_ok,t198454_ok]
  decide +kernel
def t179412 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t179412_ok : checkTreeNode 12 85 13 [1,8,0,10,6,0,7,4,0,3,2] [12] [] t179412 = true := by
  decide +kernel
def t179411 : CertTree := (.conflictDup 0 3 7 10)
theorem t179411_ok : checkTreeNode 12 85 13 [1,8,10,0,6,0,7,4,12,3,2] [] [] t179411 = true := by
  decide +kernel
def t179410 : CertTree := (.conflictDup 0 3 5 7)
theorem t179410_ok : checkTreeNode 12 85 13 [1,8,10,0,6,12,7,4,0,3,2] [] [] t179410 = true := by
  decide +kernel
def t179409 : CertTree := (.conflictDup 1 3 3 5)
theorem t179409_ok : checkTreeNode 12 85 13 [1,8,10,12,6,0,7,4,0,3,2] [] [] t179409 = true := by
  decide +kernel
def t179408 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179408_ok : checkTreeNode 12 85 13 [1,8,10,0,6,0,7,4,0,3,2] [12] [] t179408 = true := by
  decide +kernel
def t147057 : CertTree := (.advance 6 8 t179466)
theorem t147057_ok : checkTreeNode 12 85 12 [1,10,0,7,9,6,8,4,0,3,2] [] [] t147057 = true := by
  dsimp only [t147057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179466_ok]
  decide +kernel
def t147056 : CertTree := (.advance 6 8 t179465)
theorem t147056_ok : checkTreeNode 12 85 12 [1,10,9,7,0,6,8,4,0,3,2] [] [] t147056 = true := by
  dsimp only [t147056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179465_ok]
  decide +kernel
def t147055 : CertTree := (.conflictDup 5 7 8 10)
theorem t147055_ok : checkTreeNode 12 85 12 [1,9,0,7,0,6,8,4,11,3,2] [] [] t147055 = true := by
  decide +kernel
def t147054 : CertTree := (.conflictDup 3 5 5 8)
theorem t147054_ok : checkTreeNode 12 85 12 [1,9,0,7,11,6,8,4,0,3,2] [] [] t147054 = true := by
  decide +kernel
def t147053 : CertTree := (.conflictDup 2 4 5 8)
theorem t147053_ok : checkTreeNode 12 85 12 [1,9,11,7,0,6,8,4,0,3,2] [] [] t147053 = true := by
  decide +kernel
def t147052 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147052_ok : checkTreeNode 12 85 12 [1,9,0,7,0,6,8,4,0,3,2] [11] [] t147052 = true := by
  decide +kernel
def t147051 : CertTree := (.branch false t179462 [(6,t179463),(8,t179464)])
theorem t147051_ok : checkTreeNode 12 85 12 [1,10,9,7,8,6,0,4,0,3,2] [] [] t147051 = true := by
  dsimp only [t147051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179462_ok,t179463_ok,t179464_ok]
  decide +kernel
def t147050 : CertTree := (.conflictDup 4 6 8 10)
theorem t147050_ok : checkTreeNode 12 85 12 [1,9,0,7,8,6,0,4,11,3,2] [] [] t147050 = true := by
  decide +kernel
def t147049 : CertTree := (.conflictDup 3 5 6 8)
theorem t147049_ok : checkTreeNode 12 85 12 [1,9,0,7,8,6,11,4,0,3,2] [] [] t147049 = true := by
  decide +kernel
def t147048 : CertTree := (.conflictDup 0 3 3 6)
theorem t147048_ok : checkTreeNode 12 85 12 [1,9,11,7,8,6,0,4,0,3,2] [] [] t147048 = true := by
  decide +kernel
def t147047 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147047_ok : checkTreeNode 12 85 12 [1,9,0,7,8,6,0,4,0,3,2] [11] [] t147047 = true := by
  decide +kernel
def t147046 : CertTree := (.conflictDup 0 3 7 10)
theorem t147046_ok : checkTreeNode 12 85 12 [1,9,8,7,0,6,0,4,11,3,2] [] [] t147046 = true := by
  decide +kernel
def t147045 : CertTree := (.conflictDup 2 4 6 8)
theorem t147045_ok : checkTreeNode 12 85 12 [1,9,8,7,0,6,11,4,0,3,2] [] [] t147045 = true := by
  decide +kernel
def t147044 : CertTree := (.conflictDup 1 3 4 6)
theorem t147044_ok : checkTreeNode 12 85 12 [1,9,8,7,11,6,0,4,0,3,2] [] [] t147044 = true := by
  decide +kernel
def t147043 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t147043_ok : checkTreeNode 12 85 12 [1,9,8,7,0,6,0,4,0,3,2] [11] [] t147043 = true := by
  decide +kernel
def t147042 : CertTree := (.conflictDup 5 7 8 11)
theorem t147042_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,10,4,11,3,2] [] [] t147042 = true := by
  decide +kernel
def t147041 : CertTree := (.branch false t179459 [(2,t179460),(8,t179461)])
theorem t147041_ok : checkTreeNode 12 85 12 [1,8,0,7,11,6,10,4,0,3,2] [] [] t147041 = true := by
  dsimp only [t147041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179459_ok,t179460_ok,t179461_ok]
  decide +kernel
def t147040 : CertTree := (.conflictDup 0 3 5 8)
theorem t147040_ok : checkTreeNode 12 85 12 [1,8,11,7,0,6,10,4,0,3,2] [] [] t147040 = true := by
  decide +kernel
def t147039 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147039_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,10,4,0,3,2] [11] [] t147039 = true := by
  decide +kernel
def t147038 : CertTree := (.conflictDup 4 6 8 11)
theorem t147038_ok : checkTreeNode 12 85 12 [1,8,0,7,10,6,0,4,11,3,2] [] [] t147038 = true := by
  decide +kernel
def t147037 : CertTree := (.conflictDup 3 5 5 7)
theorem t147037_ok : checkTreeNode 12 85 12 [1,8,0,7,10,6,11,4,0,3,2] [] [] t147037 = true := by
  decide +kernel
def t147036 : CertTree := (.branch false t179456 [(6,t179457),(8,t179458)])
theorem t147036_ok : checkTreeNode 12 85 12 [1,8,11,7,10,6,0,4,0,3,2] [] [] t147036 = true := by
  dsimp only [t147036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179456_ok,t179457_ok,t179458_ok]
  decide +kernel
def t147035 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147035_ok : checkTreeNode 12 85 12 [1,8,0,7,10,6,0,4,0,3,2] [11] [] t147035 = true := by
  decide +kernel
def t147034 : CertTree := (.conflictDup 1 3 7 10)
theorem t147034_ok : checkTreeNode 12 85 12 [1,8,10,7,0,6,0,4,11,3,2] [] [] t147034 = true := by
  decide +kernel
def t147033 : CertTree := (.conflictDup 2 4 5 7)
theorem t147033_ok : checkTreeNode 12 85 12 [1,8,10,7,0,6,11,4,0,3,2] [] [] t147033 = true := by
  decide +kernel
def t147032 : CertTree := (.conflictDup 2 4 4 6)
theorem t147032_ok : checkTreeNode 12 85 12 [1,8,10,7,11,6,0,4,0,3,2] [] [] t147032 = true := by
  decide +kernel
def t147031 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t147031_ok : checkTreeNode 12 85 12 [1,8,10,7,0,6,0,4,0,3,2] [11] [] t147031 = true := by
  decide +kernel
def t147030 : CertTree := (.conflictDup 1 3 8 11)
theorem t147030_ok : checkTreeNode 12 85 12 [1,9,7,0,0,6,8,4,11,3,2] [] [] t147030 = true := by
  decide +kernel
def t147029 : CertTree := (.conflictDup 0 3 4 6)
theorem t147029_ok : checkTreeNode 12 85 12 [1,9,7,0,11,6,8,4,0,3,2] [] [] t147029 = true := by
  decide +kernel
def t147028 : CertTree := (.conflictDup 2 4 5 8)
theorem t147028_ok : checkTreeNode 12 85 12 [1,9,7,11,0,6,8,4,0,3,2] [] [] t147028 = true := by
  decide +kernel
def t147027 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t147027_ok : checkTreeNode 12 85 12 [1,9,7,0,0,6,8,4,0,3,2] [11] [] t147027 = true := by
  decide +kernel
def t147026 : CertTree := (.branch false t179453 [(3,t179454),(8,t179455)])
theorem t147026_ok : checkTreeNode 12 85 12 [1,10,7,0,8,6,9,4,0,3,2] [] [] t147026 = true := by
  dsimp only [t147026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179453_ok,t179454_ok,t179455_ok]
  decide +kernel
def t147025 : CertTree := (.conflictDup 1 3 8 11)
theorem t147025_ok : checkTreeNode 12 85 12 [1,9,7,0,8,6,0,4,11,3,2] [] [] t147025 = true := by
  decide +kernel
def t147024 : CertTree := (.conflictDup 0 3 5 7)
theorem t147024_ok : checkTreeNode 12 85 12 [1,9,7,0,8,6,11,4,0,3,2] [] [] t147024 = true := by
  decide +kernel
def t147023 : CertTree := (.branch false t179450 [(6,t179451),(8,t179452)])
theorem t147023_ok : checkTreeNode 12 85 12 [1,9,7,11,8,6,0,4,0,3,2] [] [] t147023 = true := by
  dsimp only [t147023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179450_ok,t179451_ok,t179452_ok]
  decide +kernel
def t147022 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t147022_ok : checkTreeNode 12 85 12 [1,9,7,0,8,6,0,4,0,3,2] [11] [] t147022 = true := by
  decide +kernel
def t147021 : CertTree := (.conflictDup 1 3 8 11)
theorem t147021_ok : checkTreeNode 12 85 12 [1,9,7,8,0,6,0,4,11,3,2] [] [] t147021 = true := by
  decide +kernel
def t147020 : CertTree := (.conflictDup 2 4 6 8)
theorem t147020_ok : checkTreeNode 12 85 12 [1,9,7,8,0,6,11,4,0,3,2] [] [] t147020 = true := by
  decide +kernel
def t147019 : CertTree := (.conflictDup 0 3 4 6)
theorem t147019_ok : checkTreeNode 12 85 12 [1,9,7,8,11,6,0,4,0,3,2] [] [] t147019 = true := by
  decide +kernel
def t147018 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t147018_ok : checkTreeNode 12 85 12 [1,9,7,8,0,6,0,4,0,3,2] [11] [] t147018 = true := by
  decide +kernel
def t147017 : CertTree := (.conflictDup 0 3 8 11)
theorem t147017_ok : checkTreeNode 12 85 12 [1,8,7,10,0,6,0,4,11,3,2] [] [] t147017 = true := by
  decide +kernel
def t147016 : CertTree := (.conflictDup 1 3 6 8)
theorem t147016_ok : checkTreeNode 12 85 12 [1,8,7,10,0,6,11,4,0,3,2] [] [] t147016 = true := by
  decide +kernel
def t147015 : CertTree := (.conflictDup 2 4 4 6)
theorem t147015_ok : checkTreeNode 12 85 12 [1,8,7,10,11,6,0,4,0,3,2] [] [] t147015 = true := by
  decide +kernel
def t147014 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t147014_ok : checkTreeNode 12 85 12 [1,8,7,10,0,6,0,4,0,3,2] [11] [] t147014 = true := by
  decide +kernel
def t147013 : CertTree := (.conflictDup 4 6 8 11)
theorem t147013_ok : checkTreeNode 12 85 12 [1,7,0,0,10,6,9,4,11,3,2] [] [] t147013 = true := by
  decide +kernel
def t147012 : CertTree := (.branch false t179447 [(2,t179448),(8,t179449)])
theorem t147012_ok : checkTreeNode 12 85 12 [1,7,0,11,10,6,9,4,0,3,2] [] [] t147012 = true := by
  dsimp only [t147012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179447_ok,t179448_ok,t179449_ok]
  decide +kernel
def t147011 : CertTree := (.conflictDup 0 3 5 8)
theorem t147011_ok : checkTreeNode 12 85 12 [1,7,11,0,10,6,9,4,0,3,2] [] [] t147011 = true := by
  decide +kernel
def t147010 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147010_ok : checkTreeNode 12 85 12 [1,7,0,0,10,6,9,4,0,3,2] [11] [] t147010 = true := by
  decide +kernel
def t147009 : CertTree := (.conflictDup 5 7 7 9)
theorem t147009_ok : checkTreeNode 12 85 12 [1,7,0,10,0,6,9,4,11,3,2] [] [] t147009 = true := by
  decide +kernel
def t147008 : CertTree := (.branch false t179444 [(2,t179445),(8,t179446)])
theorem t147008_ok : checkTreeNode 12 85 12 [1,7,0,10,11,6,9,4,0,3,2] [] [] t147008 = true := by
  dsimp only [t147008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179444_ok,t179445_ok,t179446_ok]
  decide +kernel
def t147007 : CertTree := (.conflictDup 0 3 5 8)
theorem t147007_ok : checkTreeNode 12 85 12 [1,7,11,10,0,6,9,4,0,3,2] [] [] t147007 = true := by
  decide +kernel
def t147006 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147006_ok : checkTreeNode 12 85 12 [1,7,0,10,0,6,9,4,0,3,2] [11] [] t147006 = true := by
  decide +kernel
def t147005 : CertTree := (.conflictDup 0 3 7 10)
theorem t147005_ok : checkTreeNode 12 85 12 [1,7,10,0,0,6,9,4,11,3,2] [] [] t147005 = true := by
  decide +kernel
def t147004 : CertTree := (.conflictDup 1 3 4 6)
theorem t147004_ok : checkTreeNode 12 85 12 [1,7,10,0,11,6,9,4,0,3,2] [] [] t147004 = true := by
  decide +kernel
def t147003 : CertTree := (.branch false t179441 [(4,t179442),(8,t179443)])
theorem t147003_ok : checkTreeNode 12 85 12 [1,7,10,11,0,6,9,4,0,3,2] [] [] t147003 = true := by
  dsimp only [t147003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179441_ok,t179442_ok,t179443_ok]
  decide +kernel
def t147002 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t147002_ok : checkTreeNode 12 85 12 [1,7,10,0,0,6,9,4,0,3,2] [11] [] t147002 = true := by
  decide +kernel
def t147001 : CertTree := (.conflictDup 5 7 8 11)
theorem t147001_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,10,4,11,3,2] [] [] t147001 = true := by
  decide +kernel
def t147000 : CertTree := (.conflictDup 3 5 5 8)
theorem t147000_ok : checkTreeNode 12 85 12 [1,7,0,11,9,6,10,4,0,3,2] [] [] t147000 = true := by
  decide +kernel
def t146999 : CertTree := (.branch false t179438 [(3,t179439),(8,t179440)])
theorem t146999_ok : checkTreeNode 12 85 12 [1,7,11,0,9,6,10,4,0,3,2] [] [] t146999 = true := by
  dsimp only [t146999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179438_ok,t179439_ok,t179440_ok]
  decide +kernel
def t146998 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146998_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,10,4,0,3,2] [11] [] t146998 = true := by
  decide +kernel
def t146997 : CertTree := (.conflictDup 4 6 7 9)
theorem t146997_ok : checkTreeNode 12 85 12 [1,7,0,10,9,6,0,4,11,3,2] [] [] t146997 = true := by
  decide +kernel
def t146996 : CertTree := (.conflictDup 4 6 6 8)
theorem t146996_ok : checkTreeNode 12 85 12 [1,7,0,10,9,6,11,4,0,3,2] [] [] t146996 = true := by
  decide +kernel
def t146995 : CertTree := (.conflictDup 0 3 3 5)
theorem t146995_ok : checkTreeNode 12 85 12 [1,7,11,10,9,6,0,4,0,3,2] [] [] t146995 = true := by
  decide +kernel
def t146994 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146994_ok : checkTreeNode 12 85 12 [1,7,0,10,9,6,0,4,0,3,2] [11] [] t146994 = true := by
  decide +kernel
def t146993 : CertTree := (.conflictDup 0 3 7 10)
theorem t146993_ok : checkTreeNode 12 85 12 [1,7,10,0,9,6,0,4,11,3,2] [] [] t146993 = true := by
  decide +kernel
def t146992 : CertTree := (.conflictDup 4 6 6 8)
theorem t146992_ok : checkTreeNode 12 85 12 [1,7,10,0,9,6,11,4,0,3,2] [] [] t146992 = true := by
  decide +kernel
def t146991 : CertTree := (.branch false t179435 [(6,t179436),(8,t179437)])
theorem t146991_ok : checkTreeNode 12 85 12 [1,7,10,11,9,6,0,4,0,3,2] [] [] t146991 = true := by
  dsimp only [t146991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179435_ok,t179436_ok,t179437_ok]
  decide +kernel
def t146990 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146990_ok : checkTreeNode 12 85 12 [1,7,10,0,9,6,0,4,0,3,2] [11] [] t146990 = true := by
  decide +kernel
def t146989 : CertTree := (.conflictDup 5 7 8 11)
theorem t146989_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,10,4,11,3,2] [] [] t146989 = true := by
  decide +kernel
def t146988 : CertTree := (.conflictDup 3 5 5 8)
theorem t146988_ok : checkTreeNode 12 85 12 [1,7,0,9,11,6,10,4,0,3,2] [] [] t146988 = true := by
  decide +kernel
def t146987 : CertTree := (.conflictDup 2 4 5 8)
theorem t146987_ok : checkTreeNode 12 85 12 [1,7,11,9,0,6,10,4,0,3,2] [] [] t146987 = true := by
  decide +kernel
def t146986 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146986_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,10,4,0,3,2] [11] [] t146986 = true := by
  decide +kernel
def t146985 : CertTree := (.conflictDup 4 6 8 11)
theorem t146985_ok : checkTreeNode 12 85 12 [1,7,0,9,10,6,0,4,11,3,2] [] [] t146985 = true := by
  decide +kernel
def t146984 : CertTree := (.branch false t179432 [(2,t179433),(8,t179434)])
theorem t146984_ok : checkTreeNode 12 85 12 [1,7,0,9,10,6,11,4,0,3,2] [] [] t146984 = true := by
  dsimp only [t146984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179432_ok,t179433_ok,t179434_ok]
  decide +kernel
def t146983 : CertTree := (.conflictDup 0 3 3 5)
theorem t146983_ok : checkTreeNode 12 85 12 [1,7,11,9,10,6,0,4,0,3,2] [] [] t146983 = true := by
  decide +kernel
def t146982 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146982_ok : checkTreeNode 12 85 12 [1,7,0,9,10,6,0,4,0,3,2] [11] [] t146982 = true := by
  decide +kernel
def t146981 : CertTree := (.conflictDup 0 3 7 10)
theorem t146981_ok : checkTreeNode 12 85 12 [1,7,10,9,0,6,0,4,11,3,2] [] [] t146981 = true := by
  decide +kernel
def t146980 : CertTree := (.conflictDup 1 3 5 7)
theorem t146980_ok : checkTreeNode 12 85 12 [1,7,10,9,0,6,11,4,0,3,2] [] [] t146980 = true := by
  decide +kernel
def t146979 : CertTree := (.conflictDup 1 3 4 6)
theorem t146979_ok : checkTreeNode 12 85 12 [1,7,10,9,11,6,0,4,0,3,2] [] [] t146979 = true := by
  decide +kernel
def t146978 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146978_ok : checkTreeNode 12 85 12 [1,7,10,9,0,6,0,4,0,3,2] [11] [] t146978 = true := by
  decide +kernel
def t146977 : CertTree := (.conflictDup 1 3 8 11)
theorem t146977_ok : checkTreeNode 12 85 12 [1,7,9,10,0,6,0,4,11,3,2] [] [] t146977 = true := by
  decide +kernel
def t146976 : CertTree := (.conflictDup 0 3 5 7)
theorem t146976_ok : checkTreeNode 12 85 12 [1,7,9,10,0,6,11,4,0,3,2] [] [] t146976 = true := by
  decide +kernel
def t146975 : CertTree := (.conflictDup 0 3 4 6)
theorem t146975_ok : checkTreeNode 12 85 12 [1,7,9,10,11,6,0,4,0,3,2] [] [] t146975 = true := by
  decide +kernel
def t146974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146974_ok : checkTreeNode 12 85 12 [1,7,9,10,0,6,0,4,0,3,2] [11] [] t146974 = true := by
  decide +kernel
def t146973 : CertTree := (.branch false t179428 [(2,t179429),(3,t179430),(8,t179431)])
theorem t146973_ok : checkTreeNode 12 85 12 [1,9,0,0,6,8,7,4,0,3,2] [] [] t146973 = true := by
  dsimp only [t146973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179428_ok,t179429_ok,t179430_ok,t179431_ok]
  decide +kernel
def t146972 : CertTree := (.branch false t179424 [(2,t179425),(5,t179426),(8,t179427)])
theorem t146972_ok : checkTreeNode 12 85 12 [1,9,0,8,6,0,7,4,0,3,2] [] [] t146972 = true := by
  dsimp only [t146972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179424_ok,t179425_ok,t179426_ok,t179427_ok]
  decide +kernel
def t146971 : CertTree := (.branch false t179420 [(3,t179421),(5,t179422),(8,t179423)])
theorem t146971_ok : checkTreeNode 12 85 12 [1,9,8,0,6,0,7,4,0,3,2] [] [] t146971 = true := by
  dsimp only [t146971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179420_ok,t179421_ok,t179422_ok,t179423_ok]
  decide +kernel
def t146970 : CertTree := (.branch false t179416 [(2,t179417),(3,t179418),(8,t179419)])
theorem t146970_ok : checkTreeNode 12 85 12 [1,8,0,0,6,10,7,4,0,3,2] [] [] t146970 = true := by
  dsimp only [t146970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179416_ok,t179417_ok,t179418_ok,t179419_ok]
  decide +kernel
def t146969 : CertTree := (.branch false t179412 [(2,t179413),(5,t179414),(8,t179415)])
theorem t146969_ok : checkTreeNode 12 85 12 [1,8,0,10,6,0,7,4,0,3,2] [] [] t146969 = true := by
  dsimp only [t146969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179412_ok,t179413_ok,t179414_ok,t179415_ok]
  decide +kernel
def t146968 : CertTree := (.branch false t179408 [(3,t179409),(5,t179410),(8,t179411)])
theorem t146968_ok : checkTreeNode 12 85 12 [1,8,10,0,6,0,7,4,0,3,2] [] [] t146968 = true := by
  dsimp only [t146968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179408_ok,t179409_ok,t179410_ok,t179411_ok]
  decide +kernel
def t107153 : CertTree := (.conflictDup 4 6 8 11)
theorem t107153_ok : checkTreeNode 12 85 11 [1,0,0,7,9,6,8,4,10,3,2] [] [] t107153 = true := by
  decide +kernel
def t107152 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d261a3082),(834,p 0xa1082)] [])
theorem t107152_ok : checkTreeNode 12 85 11 [1,0,10,7,9,6,8,4,0,3,2] [] [] t107152 = true := by
  decide +kernel
def t107151 : CertTree := (.advance 0 2 t147057)
theorem t107151_ok : checkTreeNode 12 85 11 [1,10,0,7,9,6,8,4,0,3,2] [] [] t107151 = true := by
  dsimp only [t107151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147057_ok]
  decide +kernel
def t107150 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t107150_ok : checkTreeNode 12 85 11 [1,0,0,7,9,6,8,4,0,3,2] [10] [] t107150 = true := by
  decide +kernel
def t107149 : CertTree := (.conflictDup 5 7 7 9)
theorem t107149_ok : checkTreeNode 12 85 11 [1,0,9,7,0,6,8,4,10,3,2] [] [] t107149 = true := by
  decide +kernel
def t107148 : CertTree := (.conflictDup 2 4 4 6)
theorem t107148_ok : checkTreeNode 12 85 11 [1,0,9,7,10,6,8,4,0,3,2] [] [] t107148 = true := by
  decide +kernel
def t107147 : CertTree := (.advance 0 2 t147056)
theorem t107147_ok : checkTreeNode 12 85 11 [1,10,9,7,0,6,8,4,0,3,2] [] [] t107147 = true := by
  dsimp only [t107147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147056_ok]
  decide +kernel
def t107146 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t107146_ok : checkTreeNode 12 85 11 [1,0,9,7,0,6,8,4,0,3,2] [10] [] t107146 = true := by
  decide +kernel
def t107145 : CertTree := (.branch false t147052 [(2,t147053),(4,t147054),(8,t147055)])
theorem t107145_ok : checkTreeNode 12 85 11 [1,9,0,7,0,6,8,4,0,3,2] [] [] t107145 = true := by
  dsimp only [t107145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147052_ok,t147053_ok,t147054_ok,t147055_ok]
  decide +kernel
def t107144 : CertTree := (.conflictDup 3 5 8 11)
theorem t107144_ok : checkTreeNode 12 85 11 [1,0,9,7,8,6,0,4,10,3,2] [] [] t107144 = true := by
  decide +kernel
def t107143 : CertTree := (.conflictDup 4 6 6 8)
theorem t107143_ok : checkTreeNode 12 85 11 [1,0,9,7,8,6,10,4,0,3,2] [] [] t107143 = true := by
  decide +kernel
def t107142 : CertTree := (.advance 0 2 t147051)
theorem t107142_ok : checkTreeNode 12 85 11 [1,10,9,7,8,6,0,4,0,3,2] [] [] t107142 = true := by
  dsimp only [t107142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147051_ok]
  decide +kernel
def t107141 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107141_ok : checkTreeNode 12 85 11 [1,0,9,7,8,6,0,4,0,3,2] [10] [] t107141 = true := by
  decide +kernel
def t107140 : CertTree := (.branch false t147047 [(2,t147048),(6,t147049),(8,t147050)])
theorem t107140_ok : checkTreeNode 12 85 11 [1,9,0,7,8,6,0,4,0,3,2] [] [] t107140 = true := by
  dsimp only [t107140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147047_ok,t147048_ok,t147049_ok,t147050_ok]
  decide +kernel
def t107139 : CertTree := (.branch false t147043 [(4,t147044),(6,t147045),(8,t147046)])
theorem t107139_ok : checkTreeNode 12 85 11 [1,9,8,7,0,6,0,4,0,3,2] [] [] t107139 = true := by
  dsimp only [t107139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147043_ok,t147044_ok,t147045_ok,t147046_ok]
  decide +kernel
def t107138 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t107138_ok : checkTreeNode 12 85 11 [1,8,0,7,0,6,0,4,10,3,2] [] [] t107138 = true := by
  decide +kernel
def t107137 : CertTree := (.branch false t147039 [(2,t147040),(4,t147041),(8,t147042)])
theorem t107137_ok : checkTreeNode 12 85 11 [1,8,0,7,0,6,10,4,0,3,2] [] [] t107137 = true := by
  dsimp only [t107137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147039_ok,t147040_ok,t147041_ok,t147042_ok]
  decide +kernel
def t107136 : CertTree := (.branch false t147035 [(2,t147036),(6,t147037),(8,t147038)])
theorem t107136_ok : checkTreeNode 12 85 11 [1,8,0,7,10,6,0,4,0,3,2] [] [] t107136 = true := by
  dsimp only [t107136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147035_ok,t147036_ok,t147037_ok,t147038_ok]
  decide +kernel
def t107135 : CertTree := (.branch false t147031 [(4,t147032),(6,t147033),(8,t147034)])
theorem t107135_ok : checkTreeNode 12 85 11 [1,8,10,7,0,6,0,4,0,3,2] [] [] t107135 = true := by
  dsimp only [t107135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147031_ok,t147032_ok,t147033_ok,t147034_ok]
  decide +kernel
def t107134 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107134_ok : checkTreeNode 12 85 11 [1,8,0,7,0,6,0,4,0,3,2] [10] [] t107134 = true := by
  decide +kernel
def t107133 : CertTree := (.conflictDup 4 6 8 11)
theorem t107133_ok : checkTreeNode 12 85 11 [1,0,7,0,9,6,8,4,10,3,2] [] [] t107133 = true := by
  decide +kernel
def t107132 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d261a3082),(834,p 0xa1082)] [])
theorem t107132_ok : checkTreeNode 12 85 11 [1,0,7,10,9,6,8,4,0,3,2] [] [] t107132 = true := by
  decide +kernel
def t107131 : CertTree := (.conflictDup 0 3 5 8)
theorem t107131_ok : checkTreeNode 12 85 11 [1,10,7,0,9,6,8,4,0,3,2] [] [] t107131 = true := by
  decide +kernel
def t107130 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107130_ok : checkTreeNode 12 85 11 [1,0,7,0,9,6,8,4,0,3,2] [10] [] t107130 = true := by
  decide +kernel
def t107129 : CertTree := (.conflictDup 5 7 7 9)
theorem t107129_ok : checkTreeNode 12 85 11 [1,0,7,9,0,6,8,4,10,3,2] [] [] t107129 = true := by
  decide +kernel
def t107128 : CertTree := (.conflictDup 2 4 4 6)
theorem t107128_ok : checkTreeNode 12 85 11 [1,0,7,9,10,6,8,4,0,3,2] [] [] t107128 = true := by
  decide +kernel
def t107127 : CertTree := (.conflictDup 0 3 5 8)
theorem t107127_ok : checkTreeNode 12 85 11 [1,10,7,9,0,6,8,4,0,3,2] [] [] t107127 = true := by
  decide +kernel
def t107126 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t107126_ok : checkTreeNode 12 85 11 [1,0,7,9,0,6,8,4,0,3,2] [10] [] t107126 = true := by
  decide +kernel
def t107125 : CertTree := (.branch false t147027 [(3,t147028),(4,t147029),(8,t147030)])
theorem t107125_ok : checkTreeNode 12 85 11 [1,9,7,0,0,6,8,4,0,3,2] [] [] t107125 = true := by
  dsimp only [t107125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147027_ok,t147028_ok,t147029_ok,t147030_ok]
  decide +kernel
def t107124 : CertTree := (.conflictDup 5 7 8 11)
theorem t107124_ok : checkTreeNode 12 85 11 [1,0,7,0,8,6,9,4,10,3,2] [] [] t107124 = true := by
  decide +kernel
def t107123 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t107123_ok : checkTreeNode 12 85 11 [1,0,7,10,8,6,9,4,0,3,2] [] [] t107123 = true := by
  decide +kernel
def t107122 : CertTree := (.advance 0 2 t147026)
theorem t107122_ok : checkTreeNode 12 85 11 [1,10,7,0,8,6,9,4,0,3,2] [] [] t107122 = true := by
  dsimp only [t107122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147026_ok]
  decide +kernel
def t107121 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107121_ok : checkTreeNode 12 85 11 [1,0,7,0,8,6,9,4,0,3,2] [10] [] t107121 = true := by
  decide +kernel
def t107120 : CertTree := (.conflictDup 3 5 7 10)
theorem t107120_ok : checkTreeNode 12 85 11 [1,0,7,9,8,6,0,4,10,3,2] [] [] t107120 = true := by
  decide +kernel
def t107119 : CertTree := (.conflictDup 4 6 6 8)
theorem t107119_ok : checkTreeNode 12 85 11 [1,0,7,9,8,6,10,4,0,3,2] [] [] t107119 = true := by
  decide +kernel
def t107118 : CertTree := (.conflictDup 1 3 3 5)
theorem t107118_ok : checkTreeNode 12 85 11 [1,10,7,9,8,6,0,4,0,3,2] [] [] t107118 = true := by
  decide +kernel
def t107117 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t107117_ok : checkTreeNode 12 85 11 [1,0,7,9,8,6,0,4,0,3,2] [10] [] t107117 = true := by
  decide +kernel
def t107116 : CertTree := (.branch false t147022 [(3,t147023),(6,t147024),(8,t147025)])
theorem t107116_ok : checkTreeNode 12 85 11 [1,9,7,0,8,6,0,4,0,3,2] [] [] t107116 = true := by
  dsimp only [t107116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147022_ok,t147023_ok,t147024_ok,t147025_ok]
  decide +kernel
def t107115 : CertTree := (.branch false t147018 [(4,t147019),(6,t147020),(8,t147021)])
theorem t107115_ok : checkTreeNode 12 85 11 [1,9,7,8,0,6,0,4,0,3,2] [] [] t107115 = true := by
  dsimp only [t107115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147018_ok,t147019_ok,t147020_ok,t147021_ok]
  decide +kernel
def t107114 : CertTree := (.conflictDup 1 3 8 11)
theorem t107114_ok : checkTreeNode 12 85 11 [1,8,7,0,0,6,0,4,10,3,2] [] [] t107114 = true := by
  decide +kernel
def t107113 : CertTree := (.conflictDup 0 3 5 7)
theorem t107113_ok : checkTreeNode 12 85 11 [1,8,7,0,0,6,10,4,0,3,2] [] [] t107113 = true := by
  decide +kernel
def t107112 : CertTree := (.conflictDup 0 3 4 6)
theorem t107112_ok : checkTreeNode 12 85 11 [1,8,7,0,10,6,0,4,0,3,2] [] [] t107112 = true := by
  decide +kernel
def t107111 : CertTree := (.branch false t147014 [(4,t147015),(6,t147016),(8,t147017)])
theorem t107111_ok : checkTreeNode 12 85 11 [1,8,7,10,0,6,0,4,0,3,2] [] [] t107111 = true := by
  dsimp only [t107111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147014_ok,t147015_ok,t147016_ok,t147017_ok]
  decide +kernel
def t107110 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t107110_ok : checkTreeNode 12 85 11 [1,8,7,0,0,6,0,4,0,3,2] [10] [] t107110 = true := by
  decide +kernel
def t107109 : CertTree := (.conflictDup 5 7 8 11)
theorem t107109_ok : checkTreeNode 12 85 11 [1,7,0,0,0,6,9,4,10,3,2] [] [] t107109 = true := by
  decide +kernel
def t107108 : CertTree := (.branch false t147010 [(2,t147011),(3,t147012),(8,t147013)])
theorem t107108_ok : checkTreeNode 12 85 11 [1,7,0,0,10,6,9,4,0,3,2] [] [] t107108 = true := by
  dsimp only [t107108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147010_ok,t147011_ok,t147012_ok,t147013_ok]
  decide +kernel
def t107107 : CertTree := (.branch false t147006 [(2,t147007),(4,t147008),(8,t147009)])
theorem t107107_ok : checkTreeNode 12 85 11 [1,7,0,10,0,6,9,4,0,3,2] [] [] t107107 = true := by
  dsimp only [t107107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147006_ok,t147007_ok,t147008_ok,t147009_ok]
  decide +kernel
def t107106 : CertTree := (.branch false t147002 [(3,t147003),(4,t147004),(8,t147005)])
theorem t107106_ok : checkTreeNode 12 85 11 [1,7,10,0,0,6,9,4,0,3,2] [] [] t107106 = true := by
  dsimp only [t107106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147002_ok,t147003_ok,t147004_ok,t147005_ok]
  decide +kernel
def t107105 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t107105_ok : checkTreeNode 12 85 11 [1,7,0,0,0,6,9,4,0,3,2] [10] [] t107105 = true := by
  decide +kernel
def t107104 : CertTree := (.conflictDup 4 6 8 11)
theorem t107104_ok : checkTreeNode 12 85 11 [1,7,0,0,9,6,0,4,10,3,2] [] [] t107104 = true := by
  decide +kernel
def t107103 : CertTree := (.branch false t146998 [(2,t146999),(3,t147000),(8,t147001)])
theorem t107103_ok : checkTreeNode 12 85 11 [1,7,0,0,9,6,10,4,0,3,2] [] [] t107103 = true := by
  dsimp only [t107103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146998_ok,t146999_ok,t147000_ok,t147001_ok]
  decide +kernel
def t107102 : CertTree := (.branch false t146994 [(2,t146995),(6,t146996),(8,t146997)])
theorem t107102_ok : checkTreeNode 12 85 11 [1,7,0,10,9,6,0,4,0,3,2] [] [] t107102 = true := by
  dsimp only [t107102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146994_ok,t146995_ok,t146996_ok,t146997_ok]
  decide +kernel
def t107101 : CertTree := (.branch false t146990 [(3,t146991),(6,t146992),(8,t146993)])
theorem t107101_ok : checkTreeNode 12 85 11 [1,7,10,0,9,6,0,4,0,3,2] [] [] t107101 = true := by
  dsimp only [t107101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146990_ok,t146991_ok,t146992_ok,t146993_ok]
  decide +kernel
def t107100 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107100_ok : checkTreeNode 12 85 11 [1,7,0,0,9,6,0,4,0,3,2] [10] [] t107100 = true := by
  decide +kernel
def t107099 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t107099_ok : checkTreeNode 12 85 11 [1,7,0,9,0,6,0,4,10,3,2] [] [] t107099 = true := by
  decide +kernel
def t107098 : CertTree := (.branch false t146986 [(2,t146987),(4,t146988),(8,t146989)])
theorem t107098_ok : checkTreeNode 12 85 11 [1,7,0,9,0,6,10,4,0,3,2] [] [] t107098 = true := by
  dsimp only [t107098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146986_ok,t146987_ok,t146988_ok,t146989_ok]
  decide +kernel
def t107097 : CertTree := (.branch false t146982 [(2,t146983),(6,t146984),(8,t146985)])
theorem t107097_ok : checkTreeNode 12 85 11 [1,7,0,9,10,6,0,4,0,3,2] [] [] t107097 = true := by
  dsimp only [t107097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146982_ok,t146983_ok,t146984_ok,t146985_ok]
  decide +kernel
def t107096 : CertTree := (.branch false t146978 [(4,t146979),(6,t146980),(8,t146981)])
theorem t107096_ok : checkTreeNode 12 85 11 [1,7,10,9,0,6,0,4,0,3,2] [] [] t107096 = true := by
  dsimp only [t107096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146978_ok,t146979_ok,t146980_ok,t146981_ok]
  decide +kernel
def t107095 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107095_ok : checkTreeNode 12 85 11 [1,7,0,9,0,6,0,4,0,3,2] [10] [] t107095 = true := by
  decide +kernel
def t107094 : CertTree := (.conflictDup 0 3 7 10)
theorem t107094_ok : checkTreeNode 12 85 11 [1,7,9,0,0,6,0,4,10,3,2] [] [] t107094 = true := by
  decide +kernel
def t107093 : CertTree := (.conflictDup 1 3 5 7)
theorem t107093_ok : checkTreeNode 12 85 11 [1,7,9,0,0,6,10,4,0,3,2] [] [] t107093 = true := by
  decide +kernel
def t107092 : CertTree := (.conflictDup 1 3 4 6)
theorem t107092_ok : checkTreeNode 12 85 11 [1,7,9,0,10,6,0,4,0,3,2] [] [] t107092 = true := by
  decide +kernel
def t107091 : CertTree := (.branch false t146974 [(4,t146975),(6,t146976),(8,t146977)])
theorem t107091_ok : checkTreeNode 12 85 11 [1,7,9,10,0,6,0,4,0,3,2] [] [] t107091 = true := by
  dsimp only [t107091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146974_ok,t146975_ok,t146976_ok,t146977_ok]
  decide +kernel
def t107090 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t107090_ok : checkTreeNode 12 85 11 [1,7,9,0,0,6,0,4,0,3,2] [10] [] t107090 = true := by
  decide +kernel
def t107089 : CertTree := (.conflictDup 5 7 8 11)
theorem t107089_ok : checkTreeNode 12 85 11 [1,0,9,0,6,8,7,4,10,3,2] [] [] t107089 = true := by
  decide +kernel
def t107088 : CertTree := (.conflictDup 2 4 5 8)
theorem t107088_ok : checkTreeNode 12 85 11 [1,0,9,10,6,8,7,4,0,3,2] [] [] t107088 = true := by
  decide +kernel
def t107087 : CertTree := (.conflictDup 0 2 6 8)
theorem t107087_ok : checkTreeNode 12 85 11 [1,10,9,0,6,8,7,4,0,3,2] [] [] t107087 = true := by
  decide +kernel
def t107086 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107086_ok : checkTreeNode 12 85 11 [1,0,9,0,6,8,7,4,0,3,2] [10] [] t107086 = true := by
  decide +kernel
def t107085 : CertTree := (.advance 6 8 t146973)
theorem t107085_ok : checkTreeNode 12 85 11 [1,9,0,0,6,8,7,4,0,3,2] [] [] t107085 = true := by
  dsimp only [t107085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146973_ok]
  decide +kernel
def t107084 : CertTree := (.advance 6 8 t146972)
theorem t107084_ok : checkTreeNode 12 85 11 [1,9,0,8,6,0,7,4,0,3,2] [] [] t107084 = true := by
  dsimp only [t107084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146972_ok]
  decide +kernel
def t107083 : CertTree := (.conflictDup 4 6 8 11)
theorem t107083_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,7,4,10,3,2] [] [] t107083 = true := by
  decide +kernel
def t107082 : CertTree := (.conflictDup 3 5 5 7)
theorem t107082_ok : checkTreeNode 12 85 11 [1,0,8,10,6,9,7,4,0,3,2] [] [] t107082 = true := by
  decide +kernel
def t107081 : CertTree := (.conflictDup 0 2 6 8)
theorem t107081_ok : checkTreeNode 12 85 11 [1,10,8,0,6,9,7,4,0,3,2] [] [] t107081 = true := by
  decide +kernel
def t107080 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t107080_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,7,4,0,3,2] [10] [] t107080 = true := by
  decide +kernel
def t107079 : CertTree := (.advance 6 8 t146971)
theorem t107079_ok : checkTreeNode 12 85 11 [1,9,8,0,6,0,7,4,0,3,2] [] [] t107079 = true := by
  dsimp only [t107079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146971_ok]
  decide +kernel
def t107078 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107078_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,7,4,10,3,2] [] [] t107078 = true := by
  decide +kernel
def t107077 : CertTree := (.advance 6 8 t146970)
theorem t107077_ok : checkTreeNode 12 85 11 [1,8,0,0,6,10,7,4,0,3,2] [] [] t107077 = true := by
  dsimp only [t107077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146970_ok]
  decide +kernel
def t107076 : CertTree := (.advance 6 8 t146969)
theorem t107076_ok : checkTreeNode 12 85 11 [1,8,0,10,6,0,7,4,0,3,2] [] [] t107076 = true := by
  dsimp only [t107076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146969_ok]
  decide +kernel
def t107075 : CertTree := (.advance 6 8 t146968)
theorem t107075_ok : checkTreeNode 12 85 11 [1,8,10,0,6,0,7,4,0,3,2] [] [] t107075 = true := by
  dsimp only [t107075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146968_ok]
  decide +kernel
def t107074 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107074_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,7,4,0,3,2] [10] [] t107074 = true := by
  decide +kernel
def t69004 : CertTree := (.conflictDup 5 7 8 11)
theorem t69004_ok : checkTreeNode 12 85 10 [1,0,0,7,0,6,8,4,9,3,2] [] [] t69004 = true := by
  decide +kernel
def t69003 : CertTree := (.branch false t107150 [(1,t107151),(2,t107152),(8,t107153)])
theorem t69003_ok : checkTreeNode 12 85 10 [1,0,0,7,9,6,8,4,0,3,2] [] [] t69003 = true := by
  dsimp only [t69003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107150_ok,t107151_ok,t107152_ok,t107153_ok]
  decide +kernel
def t69002 : CertTree := (.branch false t107146 [(1,t107147),(4,t107148),(8,t107149)])
theorem t69002_ok : checkTreeNode 12 85 10 [1,0,9,7,0,6,8,4,0,3,2] [] [] t69002 = true := by
  dsimp only [t69002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107146_ok,t107147_ok,t107148_ok,t107149_ok]
  decide +kernel
def t69001 : CertTree := (.advance 0 2 t107145)
theorem t69001_ok : checkTreeNode 12 85 10 [1,9,0,7,0,6,8,4,0,3,2] [] [] t69001 = true := by
  dsimp only [t69001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107145_ok]
  decide +kernel
def t69000 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t69000_ok : checkTreeNode 12 85 10 [1,0,0,7,0,6,8,4,0,3,2] [9] [] t69000 = true := by
  decide +kernel
def t68999 : CertTree := (.conflictDup 4 6 8 11)
theorem t68999_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,0,4,9,3,2] [] [] t68999 = true := by
  decide +kernel
def t68998 : CertTree := (.conflictDup 3 5 5 7)
theorem t68998_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,9,4,0,3,2] [] [] t68998 = true := by
  decide +kernel
def t68997 : CertTree := (.branch false t107141 [(1,t107142),(6,t107143),(8,t107144)])
theorem t68997_ok : checkTreeNode 12 85 10 [1,0,9,7,8,6,0,4,0,3,2] [] [] t68997 = true := by
  dsimp only [t68997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107141_ok,t107142_ok,t107143_ok,t107144_ok]
  decide +kernel
def t68996 : CertTree := (.advance 0 2 t107140)
theorem t68996_ok : checkTreeNode 12 85 10 [1,9,0,7,8,6,0,4,0,3,2] [] [] t68996 = true := by
  dsimp only [t68996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107140_ok]
  decide +kernel
def t68995 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68995_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,0,4,0,3,2] [9] [] t68995 = true := by
  decide +kernel
def t68994 : CertTree := (.dual 10002 [(714,p 0x1724e61e314818a3122082),(238,p 0x1120e61a314818a3122082),(477,p 0x1120e61a314814a3122082),(238,p 0x111ce61a314814a3122082)] [])
theorem t68994_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,0,4,9,3,2] [] [] t68994 = true := by
  decide +kernel
def t68993 : CertTree := (.conflictDup 2 4 5 7)
theorem t68993_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,9,4,0,3,2] [] [] t68993 = true := by
  decide +kernel
def t68992 : CertTree := (.conflictDup 2 4 4 6)
theorem t68992_ok : checkTreeNode 12 85 10 [1,0,8,7,9,6,0,4,0,3,2] [] [] t68992 = true := by
  decide +kernel
def t68991 : CertTree := (.advance 0 2 t107139)
theorem t68991_ok : checkTreeNode 12 85 10 [1,9,8,7,0,6,0,4,0,3,2] [] [] t68991 = true := by
  dsimp only [t68991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107139_ok]
  decide +kernel
def t68990 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68990_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,0,4,0,3,2] [9] [] t68990 = true := by
  decide +kernel
def t68989 : CertTree := (.branch false t107134 [(2,t107135),(4,t107136),(6,t107137),(8,t107138)])
theorem t68989_ok : checkTreeNode 12 85 10 [1,8,0,7,0,6,0,4,0,3,2] [] [] t68989 = true := by
  dsimp only [t68989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107134_ok,t107135_ok,t107136_ok,t107137_ok,t107138_ok]
  decide +kernel
def t68988 : CertTree := (.conflictDup 5 7 8 11)
theorem t68988_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,8,4,9,3,2] [] [] t68988 = true := by
  decide +kernel
def t68987 : CertTree := (.branch false t107130 [(1,t107131),(3,t107132),(8,t107133)])
theorem t68987_ok : checkTreeNode 12 85 10 [1,0,7,0,9,6,8,4,0,3,2] [] [] t68987 = true := by
  dsimp only [t68987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107130_ok,t107131_ok,t107132_ok,t107133_ok]
  decide +kernel
def t68986 : CertTree := (.branch false t107126 [(1,t107127),(4,t107128),(8,t107129)])
theorem t68986_ok : checkTreeNode 12 85 10 [1,0,7,9,0,6,8,4,0,3,2] [] [] t68986 = true := by
  dsimp only [t68986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107126_ok,t107127_ok,t107128_ok,t107129_ok]
  decide +kernel
def t68985 : CertTree := (.advance 0 2 t107125)
theorem t68985_ok : checkTreeNode 12 85 10 [1,9,7,0,0,6,8,4,0,3,2] [] [] t68985 = true := by
  dsimp only [t68985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107125_ok]
  decide +kernel
def t68984 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68984_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,8,4,0,3,2] [9] [] t68984 = true := by
  decide +kernel
def t68983 : CertTree := (.conflictDup 4 6 8 11)
theorem t68983_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,0,4,9,3,2] [] [] t68983 = true := by
  decide +kernel
def t68982 : CertTree := (.branch false t107121 [(1,t107122),(3,t107123),(8,t107124)])
theorem t68982_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,9,4,0,3,2] [] [] t68982 = true := by
  dsimp only [t68982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107121_ok,t107122_ok,t107123_ok,t107124_ok]
  decide +kernel
def t68981 : CertTree := (.branch false t107117 [(1,t107118),(6,t107119),(8,t107120)])
theorem t68981_ok : checkTreeNode 12 85 10 [1,0,7,9,8,6,0,4,0,3,2] [] [] t68981 = true := by
  dsimp only [t68981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107117_ok,t107118_ok,t107119_ok,t107120_ok]
  decide +kernel
def t68980 : CertTree := (.advance 0 2 t107116)
theorem t68980_ok : checkTreeNode 12 85 10 [1,9,7,0,8,6,0,4,0,3,2] [] [] t68980 = true := by
  dsimp only [t68980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107116_ok]
  decide +kernel
def t68979 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68979_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,0,4,0,3,2] [9] [] t68979 = true := by
  decide +kernel
def t68978 : CertTree := (.dual 10002 [(714,p 0x1724e61e314818a3122082),(238,p 0x1120e61a314818a3122082),(477,p 0x1120e61a314814a3122082),(238,p 0x111ce61a314814a3122082)] [])
theorem t68978_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,0,4,9,3,2] [] [] t68978 = true := by
  decide +kernel
def t68977 : CertTree := (.conflictDup 2 4 5 7)
theorem t68977_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,9,4,0,3,2] [] [] t68977 = true := by
  decide +kernel
def t68976 : CertTree := (.conflictDup 2 4 4 6)
theorem t68976_ok : checkTreeNode 12 85 10 [1,0,7,8,9,6,0,4,0,3,2] [] [] t68976 = true := by
  decide +kernel
def t68975 : CertTree := (.advance 0 2 t107115)
theorem t68975_ok : checkTreeNode 12 85 10 [1,9,7,8,0,6,0,4,0,3,2] [] [] t68975 = true := by
  dsimp only [t68975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107115_ok]
  decide +kernel
def t68974 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68974_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,0,4,0,3,2] [9] [] t68974 = true := by
  decide +kernel
def t68973 : CertTree := (.branch false t107110 [(3,t107111),(4,t107112),(6,t107113),(8,t107114)])
theorem t68973_ok : checkTreeNode 12 85 10 [1,8,7,0,0,6,0,4,0,3,2] [] [] t68973 = true := by
  dsimp only [t68973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107110_ok,t107111_ok,t107112_ok,t107113_ok,t107114_ok]
  decide +kernel
def t68972 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t68972_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,0,4,9,3,2] [] [] t68972 = true := by
  decide +kernel
def t68971 : CertTree := (.branch false t107105 [(2,t107106),(3,t107107),(4,t107108),(8,t107109)])
theorem t68971_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,9,4,0,3,2] [] [] t68971 = true := by
  dsimp only [t68971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107105_ok,t107106_ok,t107107_ok,t107108_ok,t107109_ok]
  decide +kernel
def t68970 : CertTree := (.branch false t107100 [(2,t107101),(3,t107102),(6,t107103),(8,t107104)])
theorem t68970_ok : checkTreeNode 12 85 10 [1,7,0,0,9,6,0,4,0,3,2] [] [] t68970 = true := by
  dsimp only [t68970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107100_ok,t107101_ok,t107102_ok,t107103_ok,t107104_ok]
  decide +kernel
def t68969 : CertTree := (.branch false t107095 [(2,t107096),(4,t107097),(6,t107098),(8,t107099)])
theorem t68969_ok : checkTreeNode 12 85 10 [1,7,0,9,0,6,0,4,0,3,2] [] [] t68969 = true := by
  dsimp only [t68969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107095_ok,t107096_ok,t107097_ok,t107098_ok,t107099_ok]
  decide +kernel
def t68968 : CertTree := (.branch false t107090 [(3,t107091),(4,t107092),(6,t107093),(8,t107094)])
theorem t68968_ok : checkTreeNode 12 85 10 [1,7,9,0,0,6,0,4,0,3,2] [] [] t68968 = true := by
  dsimp only [t68968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107090_ok,t107091_ok,t107092_ok,t107093_ok,t107094_ok]
  decide +kernel
def t68967 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t68967_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,0,4,0,3,2] [9] [] t68967 = true := by
  decide +kernel
def t68966 : CertTree := (.conflictDup 4 6 8 11)
theorem t68966_ok : checkTreeNode 12 85 10 [1,0,0,0,6,8,7,4,9,3,2] [] [] t68966 = true := by
  decide +kernel
def t68965 : CertTree := (.conflictDup 3 5 5 7)
theorem t68965_ok : checkTreeNode 12 85 10 [1,0,0,9,6,8,7,4,0,3,2] [] [] t68965 = true := by
  decide +kernel
def t68964 : CertTree := (.branch false t107086 [(1,t107087),(3,t107088),(8,t107089)])
theorem t68964_ok : checkTreeNode 12 85 10 [1,0,9,0,6,8,7,4,0,3,2] [] [] t68964 = true := by
  dsimp only [t68964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107086_ok,t107087_ok,t107088_ok,t107089_ok]
  decide +kernel
def t68963 : CertTree := (.advance 0 2 t107085)
theorem t68963_ok : checkTreeNode 12 85 10 [1,9,0,0,6,8,7,4,0,3,2] [] [] t68963 = true := by
  dsimp only [t68963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107085_ok]
  decide +kernel
def t68962 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t68962_ok : checkTreeNode 12 85 10 [1,0,0,0,6,8,7,4,0,3,2] [9] [] t68962 = true := by
  decide +kernel
def t68961 : CertTree := (.conflictDup 3 5 8 11)
theorem t68961_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,7,4,9,3,2] [] [] t68961 = true := by
  decide +kernel
def t68960 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t68960_ok : checkTreeNode 12 85 10 [1,0,0,8,6,9,7,4,0,3,2] [] [] t68960 = true := by
  decide +kernel
def t68959 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68959_ok : checkTreeNode 12 85 10 [1,0,9,8,6,0,7,4,0,3,2] [] [] t68959 = true := by
  decide +kernel
def t68958 : CertTree := (.advance 0 2 t107084)
theorem t68958_ok : checkTreeNode 12 85 10 [1,9,0,8,6,0,7,4,0,3,2] [] [] t68958 = true := by
  dsimp only [t68958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107084_ok]
  decide +kernel
def t68957 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68957_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,7,4,0,3,2] [9] [] t68957 = true := by
  decide +kernel
def t68956 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68956_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,7,4,9,3,2] [] [] t68956 = true := by
  decide +kernel
def t68955 : CertTree := (.branch false t107080 [(1,t107081),(3,t107082),(8,t107083)])
theorem t68955_ok : checkTreeNode 12 85 10 [1,0,8,0,6,9,7,4,0,3,2] [] [] t68955 = true := by
  dsimp only [t68955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107080_ok,t107081_ok,t107082_ok,t107083_ok]
  decide +kernel
def t68954 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t68954_ok : checkTreeNode 12 85 10 [1,0,8,9,6,0,7,4,0,3,2] [] [] t68954 = true := by
  decide +kernel
def t68953 : CertTree := (.advance 0 2 t107079)
theorem t68953_ok : checkTreeNode 12 85 10 [1,9,8,0,6,0,7,4,0,3,2] [] [] t68953 = true := by
  dsimp only [t68953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107079_ok]
  decide +kernel
def t68952 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68952_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,7,4,0,3,2] [9] [] t68952 = true := by
  decide +kernel
def t68951 : CertTree := (.branch false t107074 [(2,t107075),(3,t107076),(5,t107077),(8,t107078)])
theorem t68951_ok : checkTreeNode 12 85 10 [1,8,0,0,6,0,7,4,0,3,2] [] [] t68951 = true := by
  dsimp only [t68951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107074_ok,t107075_ok,t107076_ok,t107077_ok,t107078_ok]
  decide +kernel
def t36944 : CertTree := (.dual 8 [(1,p 0x2641cc34629048e1882),(1,p 0x2239cc34629048e1882)] [])
theorem t36944_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,0,4,8,3,2] [] [] t36944 = true := by
  decide +kernel
def t36943 : CertTree := (.branch false t69000 [(1,t69001),(2,t69002),(4,t69003),(8,t69004)])
theorem t36943_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,8,4,0,3,2] [] [] t36943 = true := by
  dsimp only [t36943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69000_ok,t69001_ok,t69002_ok,t69003_ok,t69004_ok]
  decide +kernel
def t36942 : CertTree := (.branch false t68995 [(1,t68996),(2,t68997),(6,t68998),(8,t68999)])
theorem t36942_ok : checkTreeNode 12 85 9 [1,0,0,7,8,6,0,4,0,3,2] [] [] t36942 = true := by
  dsimp only [t36942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68995_ok,t68996_ok,t68997_ok,t68998_ok,t68999_ok]
  decide +kernel
def t36941 : CertTree := (.branch false t68990 [(1,t68991),(4,t68992),(6,t68993),(8,t68994)])
theorem t36941_ok : checkTreeNode 12 85 9 [1,0,8,7,0,6,0,4,0,3,2] [] [] t36941 = true := by
  dsimp only [t36941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68990_ok,t68991_ok,t68992_ok,t68993_ok,t68994_ok]
  decide +kernel
def t36940 : CertTree := (.advance 0 2 t68989)
theorem t36940_ok : checkTreeNode 12 85 9 [1,8,0,7,0,6,0,4,0,3,2] [] [] t36940 = true := by
  dsimp only [t36940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68989_ok]
  decide +kernel
def t36939 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36939_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,0,4,0,3,2] [8] [] t36939 = true := by
  decide +kernel
def t36938 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36938_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,0,4,8,3,2] [] [] t36938 = true := by
  decide +kernel
def t36937 : CertTree := (.branch false t68984 [(1,t68985),(3,t68986),(4,t68987),(8,t68988)])
theorem t36937_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,8,4,0,3,2] [] [] t36937 = true := by
  dsimp only [t36937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68984_ok,t68985_ok,t68986_ok,t68987_ok,t68988_ok]
  decide +kernel
def t36936 : CertTree := (.branch false t68979 [(1,t68980),(3,t68981),(6,t68982),(8,t68983)])
theorem t36936_ok : checkTreeNode 12 85 9 [1,0,7,0,8,6,0,4,0,3,2] [] [] t36936 = true := by
  dsimp only [t36936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68979_ok,t68980_ok,t68981_ok,t68982_ok,t68983_ok]
  decide +kernel
def t36935 : CertTree := (.branch false t68974 [(1,t68975),(4,t68976),(6,t68977),(8,t68978)])
theorem t36935_ok : checkTreeNode 12 85 9 [1,0,7,8,0,6,0,4,0,3,2] [] [] t36935 = true := by
  dsimp only [t36935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68974_ok,t68975_ok,t68976_ok,t68977_ok,t68978_ok]
  decide +kernel
def t36934 : CertTree := (.advance 0 2 t68973)
theorem t36934_ok : checkTreeNode 12 85 9 [1,8,7,0,0,6,0,4,0,3,2] [] [] t36934 = true := by
  dsimp only [t36934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68973_ok]
  decide +kernel
def t36933 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t36933_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,0,4,0,3,2] [8] [] t36933 = true := by
  decide +kernel
def t36932 : CertTree := (.branch false t68967 [(2,t68968),(3,t68969),(4,t68970),(6,t68971),(8,t68972)])
theorem t36932_ok : checkTreeNode 12 85 9 [1,7,0,0,0,6,0,4,0,3,2] [] [] t36932 = true := by
  dsimp only [t36932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68967_ok,t68968_ok,t68969_ok,t68970_ok,t68971_ok,t68972_ok]
  decide +kernel
def t36931 : CertTree := (.conflictDup 6 8 8 10)
theorem t36931_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,7,4,8,3,2] [] [] t36931 = true := by
  decide +kernel
def t36930 : CertTree := (.branch false t68962 [(1,t68963),(2,t68964),(3,t68965),(8,t68966)])
theorem t36930_ok : checkTreeNode 12 85 9 [1,0,0,0,6,8,7,4,0,3,2] [] [] t36930 = true := by
  dsimp only [t36930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68962_ok,t68963_ok,t68964_ok,t68965_ok,t68966_ok]
  decide +kernel
def t36929 : CertTree := (.branch false t68957 [(1,t68958),(2,t68959),(5,t68960),(8,t68961)])
theorem t36929_ok : checkTreeNode 12 85 9 [1,0,0,8,6,0,7,4,0,3,2] [] [] t36929 = true := by
  dsimp only [t36929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68957_ok,t68958_ok,t68959_ok,t68960_ok,t68961_ok]
  decide +kernel
def t36928 : CertTree := (.branch false t68952 [(1,t68953),(3,t68954),(5,t68955),(8,t68956)])
theorem t36928_ok : checkTreeNode 12 85 9 [1,0,8,0,6,0,7,4,0,3,2] [] [] t36928 = true := by
  dsimp only [t36928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68952_ok,t68953_ok,t68954_ok,t68955_ok,t68956_ok]
  decide +kernel
def t36927 : CertTree := (.advance 0 2 t68951)
theorem t36927_ok : checkTreeNode 12 85 9 [1,8,0,0,6,0,7,4,0,3,2] [] [] t36927 = true := by
  dsimp only [t36927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68951_ok]
  decide +kernel
def t36926 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36926_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,7,4,0,3,2] [8] [] t36926 = true := by
  decide +kernel
def t18605 : CertTree := (.branch false t36939 [(1,t36940),(2,t36941),(4,t36942),(6,t36943),(8,t36944)])
theorem t18605_ok : checkTreeNode 12 85 8 [1,0,0,7,0,6,0,4,0,3,2] [] [] t18605 = true := by
  dsimp only [t18605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36939_ok,t36940_ok,t36941_ok,t36942_ok,t36943_ok,t36944_ok]
  decide +kernel
def t18604 : CertTree := (.branch false t36933 [(1,t36934),(3,t36935),(4,t36936),(6,t36937),(8,t36938)])
theorem t18604_ok : checkTreeNode 12 85 8 [1,0,7,0,0,6,0,4,0,3,2] [] [] t18604 = true := by
  dsimp only [t18604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36933_ok,t36934_ok,t36935_ok,t36936_ok,t36937_ok,t36938_ok]
  decide +kernel
def t18603 : CertTree := (.advance 0 2 t36932)
theorem t18603_ok : checkTreeNode 12 85 8 [1,7,0,0,0,6,0,4,0,3,2] [] [] t18603 = true := by
  dsimp only [t18603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36932_ok]
  decide +kernel
def t18602 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t18602_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,0,4,0,3,2] [7] [] t18602 = true := by
  decide +kernel
def t18601 : CertTree := (.dual 2 [(1,p 0x44d18c51638a1082)] [])
theorem t18601_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,0,4,7,3,2] [] [] t18601 = true := by
  decide +kernel
def t18600 : CertTree := (.branch false t36926 [(1,t36927),(2,t36928),(3,t36929),(5,t36930),(8,t36931)])
theorem t18600_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,7,4,0,3,2] [] [] t18600 = true := by
  dsimp only [t18600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36926_ok,t36927_ok,t36928_ok,t36929_ok,t36930_ok,t36931_ok]
  decide +kernel
end Pure12L85
