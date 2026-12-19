import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210479 : CertTree := (.conflictDup 5 8 8 10)
theorem t210479_ok : checkTreeNode 12 85 17 [1,3,9,14,11,7,10,5,16,6,2] [] [] t210479 = true := by
  decide +kernel
def t210478 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210478_ok : checkTreeNode 12 85 17 [1,3,9,14,11,7,10,5,0,6,2] [16] [] t210478 = true := by
  decide +kernel
def t210477 : CertTree := (.conflictDup 0 4 8 11)
theorem t210477_ok : checkTreeNode 12 85 17 [1,3,9,11,14,7,10,5,16,6,2] [] [] t210477 = true := by
  decide +kernel
def t210476 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210476_ok : checkTreeNode 12 85 17 [1,3,9,11,14,7,10,5,0,6,2] [16] [] t210476 = true := by
  decide +kernel
def t210475 : CertTree := (.conflictDup 2 4 7 10)
theorem t210475_ok : checkTreeNode 12 85 17 [1,3,9,16,7,11,10,5,14,6,2] [] [] t210475 = true := by
  decide +kernel
def t210474 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210474_ok : checkTreeNode 12 85 17 [1,3,9,0,7,11,10,5,14,6,2] [16] [] t210474 = true := by
  decide +kernel
def t209035 : CertTree := (.branch false t210478 [(8,t210479)])
theorem t209035_ok : checkTreeNode 12 85 16 [1,3,9,14,11,7,10,5,0,6,2] [] [] t209035 = true := by
  dsimp only [t209035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210478_ok,t210479_ok]
  decide +kernel
def t209034 : CertTree := (.branch false t210476 [(8,t210477)])
theorem t209034_ok : checkTreeNode 12 85 16 [1,3,9,11,14,7,10,5,0,6,2] [] [] t209034 = true := by
  dsimp only [t209034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210476_ok,t210477_ok]
  decide +kernel
def t209033 : CertTree := (.conflictDup 1 4 7 11)
theorem t209033_ok : checkTreeNode 12 85 16 [1,3,9,15,10,7,11,5,14,6,2] [] [] t209033 = true := by
  decide +kernel
def t209032 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209032_ok : checkTreeNode 12 85 16 [1,3,9,0,10,7,11,5,14,6,2] [15] [] t209032 = true := by
  decide +kernel
def t209031 : CertTree := (.branch false t210474 [(3,t210475)])
theorem t209031_ok : checkTreeNode 12 85 16 [1,3,9,0,7,11,10,5,14,6,2] [] [] t209031 = true := by
  dsimp only [t209031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210474_ok,t210475_ok]
  decide +kernel
def t209030 : CertTree := (.conflictDup 3 5 8 11)
theorem t209030_ok : checkTreeNode 12 85 16 [1,3,9,15,7,10,11,5,14,6,2] [] [] t209030 = true := by
  decide +kernel
def t209029 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209029_ok : checkTreeNode 12 85 16 [1,3,9,0,7,10,11,5,14,6,2] [15] [] t209029 = true := by
  decide +kernel
def t204501 : CertTree := (.conflictDup 5 8 8 11)
theorem t204501_ok : checkTreeNode 12 85 15 [1,3,9,0,11,7,10,5,14,6,2] [] [] t204501 = true := by
  decide +kernel
def t204500 : CertTree := (.advance 6 8 t209035)
theorem t204500_ok : checkTreeNode 12 85 15 [1,3,9,14,11,7,10,5,0,6,2] [] [] t204500 = true := by
  dsimp only [t204500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209035_ok]
  decide +kernel
def t204499 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204499_ok : checkTreeNode 12 85 15 [1,3,9,0,11,7,10,5,0,6,2] [14] [] t204499 = true := by
  decide +kernel
def t204498 : CertTree := (.conflictDup 5 8 8 11)
theorem t204498_ok : checkTreeNode 12 85 15 [1,3,9,11,0,7,10,5,14,6,2] [] [] t204498 = true := by
  decide +kernel
def t204497 : CertTree := (.advance 6 8 t209034)
theorem t204497_ok : checkTreeNode 12 85 15 [1,3,9,11,14,7,10,5,0,6,2] [] [] t204497 = true := by
  dsimp only [t204497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209034_ok]
  decide +kernel
def t204496 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t204496_ok : checkTreeNode 12 85 15 [1,3,9,11,0,7,10,5,0,6,2] [14] [] t204496 = true := by
  decide +kernel
def t204495 : CertTree := (.branch false t209032 [(3,t209033)])
theorem t204495_ok : checkTreeNode 12 85 15 [1,3,9,0,10,7,11,5,14,6,2] [] [] t204495 = true := by
  dsimp only [t204495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209032_ok,t209033_ok]
  decide +kernel
def t204494 : CertTree := (.conflictDup 2 4 5 8)
theorem t204494_ok : checkTreeNode 12 85 15 [1,3,9,14,10,7,11,5,0,6,2] [] [] t204494 = true := by
  decide +kernel
def t204493 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204493_ok : checkTreeNode 12 85 15 [1,3,9,0,10,7,11,5,0,6,2] [14] [] t204493 = true := by
  decide +kernel
def t204492 : CertTree := (.conflictDup 2 4 8 10)
theorem t204492_ok : checkTreeNode 12 85 15 [1,3,9,11,10,7,0,5,14,6,2] [] [] t204492 = true := by
  decide +kernel
def t204491 : CertTree := (.conflictDup 3 5 5 7)
theorem t204491_ok : checkTreeNode 12 85 15 [1,3,9,11,10,7,14,5,0,6,2] [] [] t204491 = true := by
  decide +kernel
def t204490 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204490_ok : checkTreeNode 12 85 15 [1,3,9,11,10,7,0,5,0,6,2] [14] [] t204490 = true := by
  decide +kernel
def t204489 : CertTree := (.conflictDup 1 4 8 11)
theorem t204489_ok : checkTreeNode 12 85 15 [1,3,9,10,11,7,0,5,14,6,2] [] [] t204489 = true := by
  decide +kernel
def t204488 : CertTree := (.conflictDup 2 4 6 8)
theorem t204488_ok : checkTreeNode 12 85 15 [1,3,9,10,11,7,14,5,0,6,2] [] [] t204488 = true := by
  decide +kernel
def t204487 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204487_ok : checkTreeNode 12 85 15 [1,3,9,10,11,7,0,5,0,6,2] [14] [] t204487 = true := by
  decide +kernel
def t204486 : CertTree := (.advance 6 8 t209031)
theorem t204486_ok : checkTreeNode 12 85 15 [1,3,9,0,7,11,10,5,14,6,2] [] [] t204486 = true := by
  dsimp only [t204486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209031_ok]
  decide +kernel
def t204485 : CertTree := (.conflictDup 1 4 5 8)
theorem t204485_ok : checkTreeNode 12 85 15 [1,3,9,14,7,11,10,5,0,6,2] [] [] t204485 = true := by
  decide +kernel
def t204484 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204484_ok : checkTreeNode 12 85 15 [1,3,9,0,7,11,10,5,0,6,2] [14] [] t204484 = true := by
  decide +kernel
def t204483 : CertTree := (.conflictDup 2 4 8 10)
theorem t204483_ok : checkTreeNode 12 85 15 [1,3,9,11,7,0,10,5,14,6,2] [] [] t204483 = true := by
  decide +kernel
def t204482 : CertTree := (.conflictDup 0 4 5 7)
theorem t204482_ok : checkTreeNode 12 85 15 [1,3,9,11,7,14,10,5,0,6,2] [] [] t204482 = true := by
  decide +kernel
def t204481 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204481_ok : checkTreeNode 12 85 15 [1,3,9,11,7,0,10,5,0,6,2] [14] [] t204481 = true := by
  decide +kernel
def t204480 : CertTree := (.branch false t209029 [(3,t209030)])
theorem t204480_ok : checkTreeNode 12 85 15 [1,3,9,0,7,10,11,5,14,6,2] [] [] t204480 = true := by
  dsimp only [t204480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209029_ok,t209030_ok]
  decide +kernel
def t204479 : CertTree := (.conflictDup 1 4 5 8)
theorem t204479_ok : checkTreeNode 12 85 15 [1,3,9,14,7,10,11,5,0,6,2] [] [] t204479 = true := by
  decide +kernel
def t204478 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204478_ok : checkTreeNode 12 85 15 [1,3,9,0,7,10,11,5,0,6,2] [14] [] t204478 = true := by
  decide +kernel
def t204477 : CertTree := (.conflictDup 2 4 8 10)
theorem t204477_ok : checkTreeNode 12 85 15 [1,3,9,11,7,10,0,5,14,6,2] [] [] t204477 = true := by
  decide +kernel
def t204476 : CertTree := (.conflictDup 0 4 5 7)
theorem t204476_ok : checkTreeNode 12 85 15 [1,3,9,11,7,10,14,5,0,6,2] [] [] t204476 = true := by
  decide +kernel
def t204475 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204475_ok : checkTreeNode 12 85 15 [1,3,9,11,7,10,0,5,0,6,2] [14] [] t204475 = true := by
  decide +kernel
def t204474 : CertTree := (.conflictDup 1 4 8 11)
theorem t204474_ok : checkTreeNode 12 85 15 [1,3,9,10,7,0,11,5,14,6,2] [] [] t204474 = true := by
  decide +kernel
def t204473 : CertTree := (.conflictDup 0 5 5 8)
theorem t204473_ok : checkTreeNode 12 85 15 [1,3,9,10,7,14,11,5,0,6,2] [] [] t204473 = true := by
  decide +kernel
def t204472 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204472_ok : checkTreeNode 12 85 15 [1,3,9,10,7,0,11,5,0,6,2] [14] [] t204472 = true := by
  decide +kernel
def t204471 : CertTree := (.conflictDup 1 4 8 11)
theorem t204471_ok : checkTreeNode 12 85 15 [1,3,9,10,7,11,0,5,14,6,2] [] [] t204471 = true := by
  decide +kernel
def t204470 : CertTree := (.conflictDup 2 4 6 8)
theorem t204470_ok : checkTreeNode 12 85 15 [1,3,9,10,7,11,14,5,0,6,2] [] [] t204470 = true := by
  decide +kernel
def t204469 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204469_ok : checkTreeNode 12 85 15 [1,3,9,10,7,11,0,5,0,6,2] [14] [] t204469 = true := by
  decide +kernel
def t193361 : CertTree := (.branch false t204499 [(3,t204500),(8,t204501)])
theorem t193361_ok : checkTreeNode 12 85 14 [1,3,9,0,11,7,10,5,0,6,2] [] [] t193361 = true := by
  dsimp only [t193361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204499_ok,t204500_ok,t204501_ok]
  decide +kernel
def t193360 : CertTree := (.branch false t204496 [(4,t204497),(8,t204498)])
theorem t193360_ok : checkTreeNode 12 85 14 [1,3,9,11,0,7,10,5,0,6,2] [] [] t193360 = true := by
  dsimp only [t193360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204496_ok,t204497_ok,t204498_ok]
  decide +kernel
def t193359 : CertTree := (.branch false t204493 [(3,t204494),(8,t204495)])
theorem t193359_ok : checkTreeNode 12 85 14 [1,3,9,0,10,7,11,5,0,6,2] [] [] t193359 = true := by
  dsimp only [t193359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204493_ok,t204494_ok,t204495_ok]
  decide +kernel
def t193358 : CertTree := (.branch false t204490 [(6,t204491),(8,t204492)])
theorem t193358_ok : checkTreeNode 12 85 14 [1,3,9,11,10,7,0,5,0,6,2] [] [] t193358 = true := by
  dsimp only [t193358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204490_ok,t204491_ok,t204492_ok]
  decide +kernel
def t193357 : CertTree := (.branch false t204487 [(6,t204488),(8,t204489)])
theorem t193357_ok : checkTreeNode 12 85 14 [1,3,9,10,11,7,0,5,0,6,2] [] [] t193357 = true := by
  dsimp only [t193357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204487_ok,t204488_ok,t204489_ok]
  decide +kernel
def t193356 : CertTree := (.branch false t204484 [(3,t204485),(8,t204486)])
theorem t193356_ok : checkTreeNode 12 85 14 [1,3,9,0,7,11,10,5,0,6,2] [] [] t193356 = true := by
  dsimp only [t193356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204484_ok,t204485_ok,t204486_ok]
  decide +kernel
def t193355 : CertTree := (.branch false t204481 [(5,t204482),(8,t204483)])
theorem t193355_ok : checkTreeNode 12 85 14 [1,3,9,11,7,0,10,5,0,6,2] [] [] t193355 = true := by
  dsimp only [t193355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204481_ok,t204482_ok,t204483_ok]
  decide +kernel
def t193354 : CertTree := (.branch false t204478 [(3,t204479),(8,t204480)])
theorem t193354_ok : checkTreeNode 12 85 14 [1,3,9,0,7,10,11,5,0,6,2] [] [] t193354 = true := by
  dsimp only [t193354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204478_ok,t204479_ok,t204480_ok]
  decide +kernel
def t193353 : CertTree := (.branch false t204475 [(6,t204476),(8,t204477)])
theorem t193353_ok : checkTreeNode 12 85 14 [1,3,9,11,7,10,0,5,0,6,2] [] [] t193353 = true := by
  dsimp only [t193353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204475_ok,t204476_ok,t204477_ok]
  decide +kernel
def t193352 : CertTree := (.branch false t204472 [(5,t204473),(8,t204474)])
theorem t193352_ok : checkTreeNode 12 85 14 [1,3,9,10,7,0,11,5,0,6,2] [] [] t193352 = true := by
  dsimp only [t193352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204472_ok,t204473_ok,t204474_ok]
  decide +kernel
def t193351 : CertTree := (.branch false t204469 [(6,t204470),(8,t204471)])
theorem t193351_ok : checkTreeNode 12 85 14 [1,3,9,10,7,11,0,5,0,6,2] [] [] t193351 = true := by
  dsimp only [t193351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204469_ok,t204470_ok,t204471_ok]
  decide +kernel
def t170419 : CertTree := (.conflictDup 6 8 8 11)
theorem t170419_ok : checkTreeNode 12 85 13 [1,3,0,10,11,7,12,5,9,6,2] [] [] t170419 = true := by
  decide +kernel
def t170418 : CertTree := (.conflictDup 1 3 8 10)
theorem t170418_ok : checkTreeNode 12 85 13 [1,3,12,10,11,7,0,5,9,6,2] [] [] t170418 = true := by
  decide +kernel
def t170417 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170417_ok : checkTreeNode 12 85 13 [1,3,0,10,11,7,0,5,9,6,2] [12] [] t170417 = true := by
  decide +kernel
def t170416 : CertTree := (.conflictDup 3 5 8 11)
theorem t170416_ok : checkTreeNode 12 85 13 [1,3,0,11,9,7,10,5,12,6,2] [] [] t170416 = true := by
  decide +kernel
def t170415 : CertTree := (.conflictDup 1 3 6 8)
theorem t170415_ok : checkTreeNode 12 85 13 [1,3,12,11,9,7,10,5,0,6,2] [] [] t170415 = true := by
  decide +kernel
def t170414 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170414_ok : checkTreeNode 12 85 13 [1,3,0,11,9,7,10,5,0,6,2] [12] [] t170414 = true := by
  decide +kernel
def t170413 : CertTree := (.conflictDup 0 4 7 11)
theorem t170413_ok : checkTreeNode 12 85 13 [1,3,11,10,9,7,0,5,12,6,2] [] [] t170413 = true := by
  decide +kernel
def t170412 : CertTree := (.conflictDup 1 4 5 8)
theorem t170412_ok : checkTreeNode 12 85 13 [1,3,11,10,9,7,12,5,0,6,2] [] [] t170412 = true := by
  decide +kernel
def t170411 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170411_ok : checkTreeNode 12 85 13 [1,3,11,10,9,7,0,5,0,6,2] [12] [] t170411 = true := by
  decide +kernel
def t170410 : CertTree := (.conflictDup 3 5 8 11)
theorem t170410_ok : checkTreeNode 12 85 13 [1,3,10,11,9,7,0,5,12,6,2] [] [] t170410 = true := by
  decide +kernel
def t170409 : CertTree := (.conflictDup 1 4 5 8)
theorem t170409_ok : checkTreeNode 12 85 13 [1,3,10,11,9,7,12,5,0,6,2] [] [] t170409 = true := by
  decide +kernel
def t170408 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170408_ok : checkTreeNode 12 85 13 [1,3,10,11,9,7,0,5,0,6,2] [12] [] t170408 = true := by
  decide +kernel
def t170407 : CertTree := (.conflictDup 3 5 8 11)
theorem t170407_ok : checkTreeNode 12 85 13 [1,3,0,9,11,7,10,5,12,6,2] [] [] t170407 = true := by
  decide +kernel
def t170406 : CertTree := (.conflictDup 1 3 6 8)
theorem t170406_ok : checkTreeNode 12 85 13 [1,3,12,9,11,7,10,5,0,6,2] [] [] t170406 = true := by
  decide +kernel
def t170405 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170405_ok : checkTreeNode 12 85 13 [1,3,0,9,11,7,10,5,0,6,2] [12] [] t170405 = true := by
  decide +kernel
def t170404 : CertTree := (.conflictDup 5 7 8 10)
theorem t170404_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,11,5,12,6,2] [] [] t170404 = true := by
  decide +kernel
def t170403 : CertTree := (.conflictDup 0 3 6 8)
theorem t170403_ok : checkTreeNode 12 85 13 [1,3,12,9,10,7,11,5,0,6,2] [] [] t170403 = true := by
  decide +kernel
def t170402 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170402_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,11,5,0,6,2] [12] [] t170402 = true := by
  decide +kernel
def t170401 : CertTree := (.conflictDup 2 4 8 11)
theorem t170401_ok : checkTreeNode 12 85 13 [1,3,11,9,10,7,0,5,12,6,2] [] [] t170401 = true := by
  decide +kernel
def t170400 : CertTree := (.conflictDup 4 6 6 8)
theorem t170400_ok : checkTreeNode 12 85 13 [1,3,11,9,10,7,12,5,0,6,2] [] [] t170400 = true := by
  decide +kernel
def t170399 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170399_ok : checkTreeNode 12 85 13 [1,3,11,9,10,7,0,5,0,6,2] [12] [] t170399 = true := by
  decide +kernel
def t170398 : CertTree := (.conflictDup 3 5 8 11)
theorem t170398_ok : checkTreeNode 12 85 13 [1,3,10,9,11,7,0,5,12,6,2] [] [] t170398 = true := by
  decide +kernel
def t170397 : CertTree := (.conflictDup 2 4 5 7)
theorem t170397_ok : checkTreeNode 12 85 13 [1,3,10,9,11,7,12,5,0,6,2] [] [] t170397 = true := by
  decide +kernel
def t170396 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170396_ok : checkTreeNode 12 85 13 [1,3,10,9,11,7,0,5,0,6,2] [12] [] t170396 = true := by
  decide +kernel
def t170395 : CertTree := (.advance 0 3 t193361)
theorem t170395_ok : checkTreeNode 12 85 13 [1,3,9,0,11,7,10,5,0,6,2] [] [] t170395 = true := by
  dsimp only [t170395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193361_ok]
  decide +kernel
def t170394 : CertTree := (.advance 0 3 t193360)
theorem t170394_ok : checkTreeNode 12 85 13 [1,3,9,11,0,7,10,5,0,6,2] [] [] t170394 = true := by
  dsimp only [t170394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193360_ok]
  decide +kernel
def t170393 : CertTree := (.advance 0 3 t193359)
theorem t170393_ok : checkTreeNode 12 85 13 [1,3,9,0,10,7,11,5,0,6,2] [] [] t170393 = true := by
  dsimp only [t170393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193359_ok]
  decide +kernel
def t170392 : CertTree := (.advance 0 3 t193358)
theorem t170392_ok : checkTreeNode 12 85 13 [1,3,9,11,10,7,0,5,0,6,2] [] [] t170392 = true := by
  dsimp only [t170392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193358_ok]
  decide +kernel
def t170391 : CertTree := (.advance 0 3 t193357)
theorem t170391_ok : checkTreeNode 12 85 13 [1,3,9,10,11,7,0,5,0,6,2] [] [] t170391 = true := by
  dsimp only [t170391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193357_ok]
  decide +kernel
def t170390 : CertTree := (.conflictDup 3 5 8 10)
theorem t170390_ok : checkTreeNode 12 85 13 [1,3,0,11,7,10,9,5,12,6,2] [] [] t170390 = true := by
  decide +kernel
def t170389 : CertTree := (.conflictDup 1 4 4 7)
theorem t170389_ok : checkTreeNode 12 85 13 [1,3,12,11,7,10,9,5,0,6,2] [] [] t170389 = true := by
  decide +kernel
def t170388 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170388_ok : checkTreeNode 12 85 13 [1,3,0,11,7,10,9,5,0,6,2] [12] [] t170388 = true := by
  decide +kernel
def t170387 : CertTree := (.conflictDup 5 7 8 11)
theorem t170387_ok : checkTreeNode 12 85 13 [1,3,0,10,7,11,9,5,12,6,2] [] [] t170387 = true := by
  decide +kernel
def t170386 : CertTree := (.conflictDup 1 4 5 8)
theorem t170386_ok : checkTreeNode 12 85 13 [1,3,12,10,7,11,9,5,0,6,2] [] [] t170386 = true := by
  decide +kernel
def t170385 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170385_ok : checkTreeNode 12 85 13 [1,3,0,10,7,11,9,5,0,6,2] [12] [] t170385 = true := by
  decide +kernel
def t170384 : CertTree := (.conflictDup 3 5 8 10)
theorem t170384_ok : checkTreeNode 12 85 13 [1,3,0,11,7,9,10,5,12,6,2] [] [] t170384 = true := by
  decide +kernel
def t170383 : CertTree := (.conflictDup 1 3 6 8)
theorem t170383_ok : checkTreeNode 12 85 13 [1,3,12,11,7,9,10,5,0,6,2] [] [] t170383 = true := by
  decide +kernel
def t170382 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170382_ok : checkTreeNode 12 85 13 [1,3,0,11,7,9,10,5,0,6,2] [12] [] t170382 = true := by
  decide +kernel
def t170381 : CertTree := (.conflictDup 0 4 7 11)
theorem t170381_ok : checkTreeNode 12 85 13 [1,3,11,10,7,9,0,5,12,6,2] [] [] t170381 = true := by
  decide +kernel
def t170380 : CertTree := (.conflictDup 3 5 6 8)
theorem t170380_ok : checkTreeNode 12 85 13 [1,3,11,10,7,9,12,5,0,6,2] [] [] t170380 = true := by
  decide +kernel
def t170379 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170379_ok : checkTreeNode 12 85 13 [1,3,11,10,7,9,0,5,0,6,2] [12] [] t170379 = true := by
  decide +kernel
def t170378 : CertTree := (.conflictDup 3 5 8 10)
theorem t170378_ok : checkTreeNode 12 85 13 [1,3,10,11,7,9,0,5,12,6,2] [] [] t170378 = true := by
  decide +kernel
def t170377 : CertTree := (.conflictDup 2 4 5 7)
theorem t170377_ok : checkTreeNode 12 85 13 [1,3,10,11,7,9,12,5,0,6,2] [] [] t170377 = true := by
  decide +kernel
def t170376 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170376_ok : checkTreeNode 12 85 13 [1,3,10,11,7,9,0,5,0,6,2] [12] [] t170376 = true := by
  decide +kernel
def t170375 : CertTree := (.conflictDup 4 6 8 10)
theorem t170375_ok : checkTreeNode 12 85 13 [1,3,0,9,7,11,10,5,12,6,2] [] [] t170375 = true := by
  decide +kernel
def t170374 : CertTree := (.conflictDup 1 3 6 8)
theorem t170374_ok : checkTreeNode 12 85 13 [1,3,12,9,7,11,10,5,0,6,2] [] [] t170374 = true := by
  decide +kernel
def t170373 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170373_ok : checkTreeNode 12 85 13 [1,3,0,9,7,11,10,5,0,6,2] [12] [] t170373 = true := by
  decide +kernel
def t170372 : CertTree := (.conflictDup 2 4 8 11)
theorem t170372_ok : checkTreeNode 12 85 13 [1,3,11,9,7,10,0,5,12,6,2] [] [] t170372 = true := by
  decide +kernel
def t170371 : CertTree := (.conflictDup 4 6 6 8)
theorem t170371_ok : checkTreeNode 12 85 13 [1,3,11,9,7,10,12,5,0,6,2] [] [] t170371 = true := by
  decide +kernel
def t170370 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170370_ok : checkTreeNode 12 85 13 [1,3,11,9,7,10,0,5,0,6,2] [12] [] t170370 = true := by
  decide +kernel
def t170369 : CertTree := (.conflictDup 4 6 8 10)
theorem t170369_ok : checkTreeNode 12 85 13 [1,3,10,9,7,11,0,5,12,6,2] [] [] t170369 = true := by
  decide +kernel
def t170368 : CertTree := (.conflictDup 0 4 5 7)
theorem t170368_ok : checkTreeNode 12 85 13 [1,3,10,9,7,11,12,5,0,6,2] [] [] t170368 = true := by
  decide +kernel
def t170367 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170367_ok : checkTreeNode 12 85 13 [1,3,10,9,7,11,0,5,0,6,2] [12] [] t170367 = true := by
  decide +kernel
def t170366 : CertTree := (.advance 0 3 t193356)
theorem t170366_ok : checkTreeNode 12 85 13 [1,3,9,0,7,11,10,5,0,6,2] [] [] t170366 = true := by
  dsimp only [t170366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193356_ok]
  decide +kernel
def t170365 : CertTree := (.advance 0 3 t193355)
theorem t170365_ok : checkTreeNode 12 85 13 [1,3,9,11,7,0,10,5,0,6,2] [] [] t170365 = true := by
  dsimp only [t170365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193355_ok]
  decide +kernel
def t170364 : CertTree := (.advance 0 3 t193354)
theorem t170364_ok : checkTreeNode 12 85 13 [1,3,9,0,7,10,11,5,0,6,2] [] [] t170364 = true := by
  dsimp only [t170364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193354_ok]
  decide +kernel
def t170363 : CertTree := (.advance 0 3 t193353)
theorem t170363_ok : checkTreeNode 12 85 13 [1,3,9,11,7,10,0,5,0,6,2] [] [] t170363 = true := by
  dsimp only [t170363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193353_ok]
  decide +kernel
def t170362 : CertTree := (.advance 0 3 t193352)
theorem t170362_ok : checkTreeNode 12 85 13 [1,3,9,10,7,0,11,5,0,6,2] [] [] t170362 = true := by
  dsimp only [t170362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193352_ok]
  decide +kernel
def t170361 : CertTree := (.advance 0 3 t193351)
theorem t170361_ok : checkTreeNode 12 85 13 [1,3,9,10,7,11,0,5,0,6,2] [] [] t170361 = true := by
  dsimp only [t170361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193351_ok]
  decide +kernel
def t135360 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t135360_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,11,5,9,6,2] [] [] t135360 = true := by
  decide +kernel
def t135359 : CertTree := (.branch false t170417 [(2,t170418),(6,t170419)])
theorem t135359_ok : checkTreeNode 12 85 12 [1,3,0,10,11,7,0,5,9,6,2] [] [] t135359 = true := by
  dsimp only [t135359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170417_ok,t170418_ok,t170419_ok]
  decide +kernel
def t135358 : CertTree := (.conflictDup 0 3 8 10)
theorem t135358_ok : checkTreeNode 12 85 12 [1,3,11,10,0,7,0,5,9,6,2] [] [] t135358 = true := by
  decide +kernel
def t135357 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135357_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,0,5,9,6,2] [11] [] t135357 = true := by
  decide +kernel
def t135356 : CertTree := (.conflictDup 4 6 8 10)
theorem t135356_ok : checkTreeNode 12 85 12 [1,3,0,0,10,7,9,5,11,6,2] [] [] t135356 = true := by
  decide +kernel
def t135355 : CertTree := (.conflictDup 3 5 5 8)
theorem t135355_ok : checkTreeNode 12 85 12 [1,3,0,11,10,7,9,5,0,6,2] [] [] t135355 = true := by
  decide +kernel
def t135354 : CertTree := (.conflictDup 1 3 6 8)
theorem t135354_ok : checkTreeNode 12 85 12 [1,3,11,0,10,7,9,5,0,6,2] [] [] t135354 = true := by
  decide +kernel
def t135353 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135353_ok : checkTreeNode 12 85 12 [1,3,0,0,10,7,9,5,0,6,2] [11] [] t135353 = true := by
  decide +kernel
def t135352 : CertTree := (.conflictDup 5 7 7 9)
theorem t135352_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,9,5,11,6,2] [] [] t135352 = true := by
  decide +kernel
def t135351 : CertTree := (.conflictDup 3 5 5 8)
theorem t135351_ok : checkTreeNode 12 85 12 [1,3,0,10,11,7,9,5,0,6,2] [] [] t135351 = true := by
  decide +kernel
def t135350 : CertTree := (.conflictDup 1 3 6 8)
theorem t135350_ok : checkTreeNode 12 85 12 [1,3,11,10,0,7,9,5,0,6,2] [] [] t135350 = true := by
  decide +kernel
def t135349 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135349_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,9,5,0,6,2] [11] [] t135349 = true := by
  decide +kernel
def t135348 : CertTree := (.conflictDup 5 7 8 10)
theorem t135348_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,10,5,11,6,2] [] [] t135348 = true := by
  decide +kernel
def t135347 : CertTree := (.branch false t170414 [(2,t170415),(8,t170416)])
theorem t135347_ok : checkTreeNode 12 85 12 [1,3,0,11,9,7,10,5,0,6,2] [] [] t135347 = true := by
  dsimp only [t135347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170414_ok,t170415_ok,t170416_ok]
  decide +kernel
def t135346 : CertTree := (.conflictDup 0 3 6 8)
theorem t135346_ok : checkTreeNode 12 85 12 [1,3,11,0,9,7,10,5,0,6,2] [] [] t135346 = true := by
  decide +kernel
def t135345 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135345_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,10,5,0,6,2] [11] [] t135345 = true := by
  decide +kernel
def t135344 : CertTree := (.conflictDup 3 5 8 11)
theorem t135344_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,0,5,11,6,2] [] [] t135344 = true := by
  decide +kernel
def t135343 : CertTree := (.conflictDup 4 6 6 8)
theorem t135343_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,11,5,0,6,2] [] [] t135343 = true := by
  decide +kernel
def t135342 : CertTree := (.branch false t170411 [(6,t170412),(8,t170413)])
theorem t135342_ok : checkTreeNode 12 85 12 [1,3,11,10,9,7,0,5,0,6,2] [] [] t135342 = true := by
  dsimp only [t135342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170411_ok,t170412_ok,t170413_ok]
  decide +kernel
def t135341 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135341_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,0,5,0,6,2] [11] [] t135341 = true := by
  decide +kernel
def t135340 : CertTree := (.conflictDup 4 6 7 9)
theorem t135340_ok : checkTreeNode 12 85 12 [1,3,10,0,9,7,0,5,11,6,2] [] [] t135340 = true := by
  decide +kernel
def t135339 : CertTree := (.conflictDup 4 6 6 8)
theorem t135339_ok : checkTreeNode 12 85 12 [1,3,10,0,9,7,11,5,0,6,2] [] [] t135339 = true := by
  decide +kernel
def t135338 : CertTree := (.branch false t170408 [(6,t170409),(8,t170410)])
theorem t135338_ok : checkTreeNode 12 85 12 [1,3,10,11,9,7,0,5,0,6,2] [] [] t135338 = true := by
  dsimp only [t135338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170408_ok,t170409_ok,t170410_ok]
  decide +kernel
def t135337 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t135337_ok : checkTreeNode 12 85 12 [1,3,10,0,9,7,0,5,0,6,2] [11] [] t135337 = true := by
  decide +kernel
def t135336 : CertTree := (.conflictDup 5 7 8 11)
theorem t135336_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,11,5,10,6,2] [] [] t135336 = true := by
  decide +kernel
def t135335 : CertTree := (.conflictDup 4 6 8 11)
theorem t135335_ok : checkTreeNode 12 85 12 [1,3,0,9,11,7,0,5,10,6,2] [] [] t135335 = true := by
  decide +kernel
def t135334 : CertTree := (.conflictDup 1 4 7 11)
theorem t135334_ok : checkTreeNode 12 85 12 [1,3,11,9,0,7,0,5,10,6,2] [] [] t135334 = true := by
  decide +kernel
def t135333 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135333_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,0,5,10,6,2] [11] [] t135333 = true := by
  decide +kernel
def t135332 : CertTree := (.conflictDup 5 7 8 10)
theorem t135332_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,10,5,11,6,2] [] [] t135332 = true := by
  decide +kernel
def t135331 : CertTree := (.branch false t170405 [(2,t170406),(8,t170407)])
theorem t135331_ok : checkTreeNode 12 85 12 [1,3,0,9,11,7,10,5,0,6,2] [] [] t135331 = true := by
  dsimp only [t135331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170405_ok,t170406_ok,t170407_ok]
  decide +kernel
def t135330 : CertTree := (.conflictDup 0 3 6 8)
theorem t135330_ok : checkTreeNode 12 85 12 [1,3,11,9,0,7,10,5,0,6,2] [] [] t135330 = true := by
  decide +kernel
def t135329 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135329_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,10,5,0,6,2] [11] [] t135329 = true := by
  decide +kernel
def t135328 : CertTree := (.conflictDup 3 5 8 11)
theorem t135328_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,0,5,11,6,2] [] [] t135328 = true := by
  decide +kernel
def t135327 : CertTree := (.branch false t170402 [(2,t170403),(8,t170404)])
theorem t135327_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,11,5,0,6,2] [] [] t135327 = true := by
  dsimp only [t135327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170402_ok,t170403_ok,t170404_ok]
  decide +kernel
def t135326 : CertTree := (.branch false t170399 [(6,t170400),(8,t170401)])
theorem t135326_ok : checkTreeNode 12 85 12 [1,3,11,9,10,7,0,5,0,6,2] [] [] t135326 = true := by
  dsimp only [t135326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170399_ok,t170400_ok,t170401_ok]
  decide +kernel
def t135325 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135325_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,0,5,0,6,2] [11] [] t135325 = true := by
  decide +kernel
def t135324 : CertTree := (.conflictDup 2 4 8 11)
theorem t135324_ok : checkTreeNode 12 85 12 [1,3,10,9,0,7,0,5,11,6,2] [] [] t135324 = true := by
  decide +kernel
def t135323 : CertTree := (.conflictDup 0 4 5 8)
theorem t135323_ok : checkTreeNode 12 85 12 [1,3,10,9,0,7,11,5,0,6,2] [] [] t135323 = true := by
  decide +kernel
def t135322 : CertTree := (.branch false t170396 [(6,t170397),(8,t170398)])
theorem t135322_ok : checkTreeNode 12 85 12 [1,3,10,9,11,7,0,5,0,6,2] [] [] t135322 = true := by
  dsimp only [t135322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170396_ok,t170397_ok,t170398_ok]
  decide +kernel
def t135321 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135321_ok : checkTreeNode 12 85 12 [1,3,10,9,0,7,0,5,0,6,2] [11] [] t135321 = true := by
  decide +kernel
def t135320 : CertTree := (.conflictDup 5 7 8 10)
theorem t135320_ok : checkTreeNode 12 85 12 [1,3,9,0,0,7,10,5,11,6,2] [] [] t135320 = true := by
  decide +kernel
def t135319 : CertTree := (.advance 1 3 t170395)
theorem t135319_ok : checkTreeNode 12 85 12 [1,3,9,0,11,7,10,5,0,6,2] [] [] t135319 = true := by
  dsimp only [t135319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170395_ok]
  decide +kernel
def t135318 : CertTree := (.advance 1 3 t170394)
theorem t135318_ok : checkTreeNode 12 85 12 [1,3,9,11,0,7,10,5,0,6,2] [] [] t135318 = true := by
  dsimp only [t135318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170394_ok]
  decide +kernel
def t135317 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t135317_ok : checkTreeNode 12 85 12 [1,3,9,0,0,7,10,5,0,6,2] [11] [] t135317 = true := by
  decide +kernel
def t135316 : CertTree := (.conflictDup 4 6 8 10)
theorem t135316_ok : checkTreeNode 12 85 12 [1,3,9,0,10,7,0,5,11,6,2] [] [] t135316 = true := by
  decide +kernel
def t135315 : CertTree := (.advance 1 3 t170393)
theorem t135315_ok : checkTreeNode 12 85 12 [1,3,9,0,10,7,11,5,0,6,2] [] [] t135315 = true := by
  dsimp only [t135315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170393_ok]
  decide +kernel
def t135314 : CertTree := (.advance 1 3 t170392)
theorem t135314_ok : checkTreeNode 12 85 12 [1,3,9,11,10,7,0,5,0,6,2] [] [] t135314 = true := by
  dsimp only [t135314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170392_ok]
  decide +kernel
def t135313 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t135313_ok : checkTreeNode 12 85 12 [1,3,9,0,10,7,0,5,0,6,2] [11] [] t135313 = true := by
  decide +kernel
def t135312 : CertTree := (.conflictDup 2 4 8 11)
theorem t135312_ok : checkTreeNode 12 85 12 [1,3,9,10,0,7,0,5,11,6,2] [] [] t135312 = true := by
  decide +kernel
def t135311 : CertTree := (.conflictDup 0 4 5 8)
theorem t135311_ok : checkTreeNode 12 85 12 [1,3,9,10,0,7,11,5,0,6,2] [] [] t135311 = true := by
  decide +kernel
def t135310 : CertTree := (.advance 1 3 t170391)
theorem t135310_ok : checkTreeNode 12 85 12 [1,3,9,10,11,7,0,5,0,6,2] [] [] t135310 = true := by
  dsimp only [t135310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170391_ok]
  decide +kernel
def t135309 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135309_ok : checkTreeNode 12 85 12 [1,3,9,10,0,7,0,5,0,6,2] [11] [] t135309 = true := by
  decide +kernel
def t135308 : CertTree := (.conflictDup 4 6 8 11)
theorem t135308_ok : checkTreeNode 12 85 12 [1,3,0,0,7,11,9,5,10,6,2] [] [] t135308 = true := by
  decide +kernel
def t135307 : CertTree := (.conflictDup 3 5 8 11)
theorem t135307_ok : checkTreeNode 12 85 12 [1,3,0,11,7,0,9,5,10,6,2] [] [] t135307 = true := by
  decide +kernel
def t135306 : CertTree := (.conflictDup 0 3 7 9)
theorem t135306_ok : checkTreeNode 12 85 12 [1,3,11,0,7,0,9,5,10,6,2] [] [] t135306 = true := by
  decide +kernel
def t135305 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135305_ok : checkTreeNode 12 85 12 [1,3,0,0,7,0,9,5,10,6,2] [11] [] t135305 = true := by
  decide +kernel
def t135304 : CertTree := (.conflictDup 5 7 8 11)
theorem t135304_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,9,5,11,6,2] [] [] t135304 = true := by
  decide +kernel
def t135303 : CertTree := (.branch false t170388 [(2,t170389),(8,t170390)])
theorem t135303_ok : checkTreeNode 12 85 12 [1,3,0,11,7,10,9,5,0,6,2] [] [] t135303 = true := by
  dsimp only [t135303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170388_ok,t170389_ok,t170390_ok]
  decide +kernel
def t135302 : CertTree := (.conflictDup 1 3 6 8)
theorem t135302_ok : checkTreeNode 12 85 12 [1,3,11,0,7,10,9,5,0,6,2] [] [] t135302 = true := by
  decide +kernel
def t135301 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135301_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,9,5,0,6,2] [11] [] t135301 = true := by
  decide +kernel
def t135300 : CertTree := (.conflictDup 3 5 8 10)
theorem t135300_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,9,5,11,6,2] [] [] t135300 = true := by
  decide +kernel
def t135299 : CertTree := (.branch false t170385 [(2,t170386),(8,t170387)])
theorem t135299_ok : checkTreeNode 12 85 12 [1,3,0,10,7,11,9,5,0,6,2] [] [] t135299 = true := by
  dsimp only [t135299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170385_ok,t170386_ok,t170387_ok]
  decide +kernel
def t135298 : CertTree := (.conflictDup 1 3 6 8)
theorem t135298_ok : checkTreeNode 12 85 12 [1,3,11,10,7,0,9,5,0,6,2] [] [] t135298 = true := by
  decide +kernel
def t135297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135297_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,9,5,0,6,2] [11] [] t135297 = true := by
  decide +kernel
def t135296 : CertTree := (.conflictDup 5 7 8 11)
theorem t135296_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,10,5,11,6,2] [] [] t135296 = true := by
  decide +kernel
def t135295 : CertTree := (.branch false t170382 [(2,t170383),(8,t170384)])
theorem t135295_ok : checkTreeNode 12 85 12 [1,3,0,11,7,9,10,5,0,6,2] [] [] t135295 = true := by
  dsimp only [t135295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170382_ok,t170383_ok,t170384_ok]
  decide +kernel
def t135294 : CertTree := (.conflictDup 0 3 6 8)
theorem t135294_ok : checkTreeNode 12 85 12 [1,3,11,0,7,9,10,5,0,6,2] [] [] t135294 = true := by
  decide +kernel
def t135293 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135293_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,10,5,0,6,2] [11] [] t135293 = true := by
  decide +kernel
def t135292 : CertTree := (.conflictDup 3 5 8 10)
theorem t135292_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,0,5,11,6,2] [] [] t135292 = true := by
  decide +kernel
def t135291 : CertTree := (.conflictDup 4 6 6 8)
theorem t135291_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,11,5,0,6,2] [] [] t135291 = true := by
  decide +kernel
def t135290 : CertTree := (.branch false t170379 [(6,t170380),(8,t170381)])
theorem t135290_ok : checkTreeNode 12 85 12 [1,3,11,10,7,9,0,5,0,6,2] [] [] t135290 = true := by
  dsimp only [t135290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170379_ok,t170380_ok,t170381_ok]
  decide +kernel
def t135289 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135289_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,0,5,0,6,2] [11] [] t135289 = true := by
  decide +kernel
def t135288 : CertTree := (.conflictDup 4 6 7 9)
theorem t135288_ok : checkTreeNode 12 85 12 [1,3,10,0,7,9,0,5,11,6,2] [] [] t135288 = true := by
  decide +kernel
def t135287 : CertTree := (.conflictDup 4 6 6 8)
theorem t135287_ok : checkTreeNode 12 85 12 [1,3,10,0,7,9,11,5,0,6,2] [] [] t135287 = true := by
  decide +kernel
def t135286 : CertTree := (.branch false t170376 [(6,t170377),(8,t170378)])
theorem t135286_ok : checkTreeNode 12 85 12 [1,3,10,11,7,9,0,5,0,6,2] [] [] t135286 = true := by
  dsimp only [t135286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170376_ok,t170377_ok,t170378_ok]
  decide +kernel
def t135285 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t135285_ok : checkTreeNode 12 85 12 [1,3,10,0,7,9,0,5,0,6,2] [11] [] t135285 = true := by
  decide +kernel
def t135284 : CertTree := (.conflictDup 3 5 7 9)
theorem t135284_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,10,5,11,6,2] [] [] t135284 = true := by
  decide +kernel
def t135283 : CertTree := (.branch false t170373 [(2,t170374),(8,t170375)])
theorem t135283_ok : checkTreeNode 12 85 12 [1,3,0,9,7,11,10,5,0,6,2] [] [] t135283 = true := by
  dsimp only [t135283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170373_ok,t170374_ok,t170375_ok]
  decide +kernel
def t135282 : CertTree := (.conflictDup 0 3 6 8)
theorem t135282_ok : checkTreeNode 12 85 12 [1,3,11,9,7,0,10,5,0,6,2] [] [] t135282 = true := by
  decide +kernel
def t135281 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135281_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,10,5,0,6,2] [11] [] t135281 = true := by
  decide +kernel
def t135280 : CertTree := (.conflictDup 4 6 8 10)
theorem t135280_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,0,5,11,6,2] [] [] t135280 = true := by
  decide +kernel
def t135279 : CertTree := (.conflictDup 3 5 6 8)
theorem t135279_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,11,5,0,6,2] [] [] t135279 = true := by
  decide +kernel
def t135278 : CertTree := (.branch false t170370 [(6,t170371),(8,t170372)])
theorem t135278_ok : checkTreeNode 12 85 12 [1,3,11,9,7,10,0,5,0,6,2] [] [] t135278 = true := by
  dsimp only [t135278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170370_ok,t170371_ok,t170372_ok]
  decide +kernel
def t135277 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135277_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,0,5,0,6,2] [11] [] t135277 = true := by
  decide +kernel
def t135276 : CertTree := (.conflictDup 2 4 8 11)
theorem t135276_ok : checkTreeNode 12 85 12 [1,3,10,9,7,0,0,5,11,6,2] [] [] t135276 = true := by
  decide +kernel
def t135275 : CertTree := (.conflictDup 3 5 6 8)
theorem t135275_ok : checkTreeNode 12 85 12 [1,3,10,9,7,0,11,5,0,6,2] [] [] t135275 = true := by
  decide +kernel
def t135274 : CertTree := (.branch false t170367 [(6,t170368),(8,t170369)])
theorem t135274_ok : checkTreeNode 12 85 12 [1,3,10,9,7,11,0,5,0,6,2] [] [] t135274 = true := by
  dsimp only [t135274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170367_ok,t170368_ok,t170369_ok]
  decide +kernel
def t135273 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t135273_ok : checkTreeNode 12 85 12 [1,3,10,9,7,0,0,5,0,6,2] [11] [] t135273 = true := by
  decide +kernel
def t135272 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(2,p 0x63182108)] [])
theorem t135272_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,10,5,11,6,2] [] [] t135272 = true := by
  decide +kernel
def t135271 : CertTree := (.advance 1 3 t170366)
theorem t135271_ok : checkTreeNode 12 85 12 [1,3,9,0,7,11,10,5,0,6,2] [] [] t135271 = true := by
  dsimp only [t135271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170366_ok]
  decide +kernel
def t135270 : CertTree := (.advance 1 3 t170365)
theorem t135270_ok : checkTreeNode 12 85 12 [1,3,9,11,7,0,10,5,0,6,2] [] [] t135270 = true := by
  dsimp only [t135270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170365_ok]
  decide +kernel
def t135269 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t135269_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,10,5,0,6,2] [11] [] t135269 = true := by
  decide +kernel
def t135268 : CertTree := (.conflictDup 4 6 8 10)
theorem t135268_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,0,5,11,6,2] [] [] t135268 = true := by
  decide +kernel
def t135267 : CertTree := (.advance 1 3 t170364)
theorem t135267_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,11,5,0,6,2] [] [] t135267 = true := by
  dsimp only [t135267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170364_ok]
  decide +kernel
def t135266 : CertTree := (.advance 1 3 t170363)
theorem t135266_ok : checkTreeNode 12 85 12 [1,3,9,11,7,10,0,5,0,6,2] [] [] t135266 = true := by
  dsimp only [t135266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170363_ok]
  decide +kernel
def t135265 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t135265_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,0,5,0,6,2] [11] [] t135265 = true := by
  decide +kernel
def t135264 : CertTree := (.conflictDup 2 4 8 11)
theorem t135264_ok : checkTreeNode 12 85 12 [1,3,9,10,7,0,0,5,11,6,2] [] [] t135264 = true := by
  decide +kernel
def t135263 : CertTree := (.advance 1 3 t170362)
theorem t135263_ok : checkTreeNode 12 85 12 [1,3,9,10,7,0,11,5,0,6,2] [] [] t135263 = true := by
  dsimp only [t135263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170362_ok]
  decide +kernel
def t135262 : CertTree := (.advance 1 3 t170361)
theorem t135262_ok : checkTreeNode 12 85 12 [1,3,9,10,7,11,0,5,0,6,2] [] [] t135262 = true := by
  dsimp only [t135262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170361_ok]
  decide +kernel
def t135261 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t135261_ok : checkTreeNode 12 85 12 [1,3,9,10,7,0,0,5,0,6,2] [11] [] t135261 = true := by
  decide +kernel
def t97077 : CertTree := (.conflictDup 5 7 8 11)
theorem t97077_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,10,5,9,6,2] [] [] t97077 = true := by
  decide +kernel
def t97076 : CertTree := (.conflictDup 4 6 8 11)
theorem t97076_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,0,5,9,6,2] [] [] t97076 = true := by
  decide +kernel
def t97075 : CertTree := (.branch false t135357 [(2,t135358),(4,t135359),(6,t135360)])
theorem t97075_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,0,5,9,6,2] [] [] t97075 = true := by
  dsimp only [t97075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135357_ok,t135358_ok,t135359_ok,t135360_ok]
  decide +kernel
def t97074 : CertTree := (.conflictDup 0 3 7 9)
theorem t97074_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,0,5,9,6,2] [] [] t97074 = true := by
  decide +kernel
def t97073 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t97073_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,0,5,9,6,2] [10] [] t97073 = true := by
  decide +kernel
def t97072 : CertTree := (.conflictDup 5 7 8 10)
theorem t97072_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,9,5,10,6,2] [] [] t97072 = true := by
  decide +kernel
def t97071 : CertTree := (.branch false t135353 [(2,t135354),(3,t135355),(8,t135356)])
theorem t97071_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,9,5,0,6,2] [] [] t97071 = true := by
  dsimp only [t97071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135353_ok,t135354_ok,t135355_ok,t135356_ok]
  decide +kernel
def t97070 : CertTree := (.branch false t135349 [(2,t135350),(4,t135351),(8,t135352)])
theorem t97070_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,9,5,0,6,2] [] [] t97070 = true := by
  dsimp only [t97070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135349_ok,t135350_ok,t135351_ok,t135352_ok]
  decide +kernel
def t97069 : CertTree := (.conflictDup 0 3 6 8)
theorem t97069_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,9,5,0,6,2] [] [] t97069 = true := by
  decide +kernel
def t97068 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t97068_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,9,5,0,6,2] [10] [] t97068 = true := by
  decide +kernel
def t97067 : CertTree := (.conflictDup 4 6 8 10)
theorem t97067_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,0,5,10,6,2] [] [] t97067 = true := by
  decide +kernel
def t97066 : CertTree := (.branch false t135345 [(2,t135346),(3,t135347),(8,t135348)])
theorem t97066_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,10,5,0,6,2] [] [] t97066 = true := by
  dsimp only [t97066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135345_ok,t135346_ok,t135347_ok,t135348_ok]
  decide +kernel
def t97065 : CertTree := (.branch false t135341 [(2,t135342),(6,t135343),(8,t135344)])
theorem t97065_ok : checkTreeNode 12 85 11 [1,3,0,10,9,7,0,5,0,6,2] [] [] t97065 = true := by
  dsimp only [t97065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135341_ok,t135342_ok,t135343_ok,t135344_ok]
  decide +kernel
def t97064 : CertTree := (.branch false t135337 [(3,t135338),(6,t135339),(8,t135340)])
theorem t97064_ok : checkTreeNode 12 85 11 [1,3,10,0,9,7,0,5,0,6,2] [] [] t97064 = true := by
  dsimp only [t97064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135337_ok,t135338_ok,t135339_ok,t135340_ok]
  decide +kernel
def t97063 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97063_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,0,5,0,6,2] [10] [] t97063 = true := by
  decide +kernel
def t97062 : CertTree := (.branch false t135333 [(2,t135334),(4,t135335),(6,t135336)])
theorem t97062_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,0,5,10,6,2] [] [] t97062 = true := by
  dsimp only [t97062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135333_ok,t135334_ok,t135335_ok,t135336_ok]
  decide +kernel
def t97061 : CertTree := (.branch false t135329 [(2,t135330),(4,t135331),(8,t135332)])
theorem t97061_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,10,5,0,6,2] [] [] t97061 = true := by
  dsimp only [t97061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135329_ok,t135330_ok,t135331_ok,t135332_ok]
  decide +kernel
def t97060 : CertTree := (.branch false t135325 [(2,t135326),(6,t135327),(8,t135328)])
theorem t97060_ok : checkTreeNode 12 85 11 [1,3,0,9,10,7,0,5,0,6,2] [] [] t97060 = true := by
  dsimp only [t97060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135325_ok,t135326_ok,t135327_ok,t135328_ok]
  decide +kernel
def t97059 : CertTree := (.branch false t135321 [(4,t135322),(6,t135323),(8,t135324)])
theorem t97059_ok : checkTreeNode 12 85 11 [1,3,10,9,0,7,0,5,0,6,2] [] [] t97059 = true := by
  dsimp only [t97059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135321_ok,t135322_ok,t135323_ok,t135324_ok]
  decide +kernel
def t97058 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97058_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,0,5,0,6,2] [10] [] t97058 = true := by
  decide +kernel
def t97057 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t97057_ok : checkTreeNode 12 85 11 [1,3,9,0,0,7,0,5,10,6,2] [] [] t97057 = true := by
  decide +kernel
def t97056 : CertTree := (.branch false t135317 [(3,t135318),(4,t135319),(8,t135320)])
theorem t97056_ok : checkTreeNode 12 85 11 [1,3,9,0,0,7,10,5,0,6,2] [] [] t97056 = true := by
  dsimp only [t97056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135317_ok,t135318_ok,t135319_ok,t135320_ok]
  decide +kernel
def t97055 : CertTree := (.branch false t135313 [(3,t135314),(6,t135315),(8,t135316)])
theorem t97055_ok : checkTreeNode 12 85 11 [1,3,9,0,10,7,0,5,0,6,2] [] [] t97055 = true := by
  dsimp only [t97055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135313_ok,t135314_ok,t135315_ok,t135316_ok]
  decide +kernel
def t97054 : CertTree := (.branch false t135309 [(4,t135310),(6,t135311),(8,t135312)])
theorem t97054_ok : checkTreeNode 12 85 11 [1,3,9,10,0,7,0,5,0,6,2] [] [] t97054 = true := by
  dsimp only [t97054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135309_ok,t135310_ok,t135311_ok,t135312_ok]
  decide +kernel
def t97053 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t97053_ok : checkTreeNode 12 85 11 [1,3,9,0,0,7,0,5,0,6,2] [10] [] t97053 = true := by
  decide +kernel
def t97052 : CertTree := (.conflictDup 6 8 8 10)
theorem t97052_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,10,5,9,6,2] [] [] t97052 = true := by
  decide +kernel
def t97051 : CertTree := (.conflictDup 4 6 8 11)
theorem t97051_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,0,5,9,6,2] [] [] t97051 = true := by
  decide +kernel
def t97050 : CertTree := (.conflictDup 3 5 8 11)
theorem t97050_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,0,5,9,6,2] [] [] t97050 = true := by
  decide +kernel
def t97049 : CertTree := (.conflictDup 0 3 7 9)
theorem t97049_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,0,5,9,6,2] [] [] t97049 = true := by
  decide +kernel
def t97048 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t97048_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,0,5,9,6,2] [10] [] t97048 = true := by
  decide +kernel
def t97047 : CertTree := (.branch false t135305 [(2,t135306),(3,t135307),(5,t135308)])
theorem t97047_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,9,5,10,6,2] [] [] t97047 = true := by
  dsimp only [t97047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135305_ok,t135306_ok,t135307_ok,t135308_ok]
  decide +kernel
def t97046 : CertTree := (.branch false t135301 [(2,t135302),(3,t135303),(8,t135304)])
theorem t97046_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,9,5,0,6,2] [] [] t97046 = true := by
  dsimp only [t97046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135301_ok,t135302_ok,t135303_ok,t135304_ok]
  decide +kernel
def t97045 : CertTree := (.branch false t135297 [(2,t135298),(5,t135299),(8,t135300)])
theorem t97045_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,9,5,0,6,2] [] [] t97045 = true := by
  dsimp only [t97045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135297_ok,t135298_ok,t135299_ok,t135300_ok]
  decide +kernel
def t97044 : CertTree := (.conflictDup 0 3 6 8)
theorem t97044_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,9,5,0,6,2] [] [] t97044 = true := by
  decide +kernel
def t97043 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97043_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,9,5,0,6,2] [10] [] t97043 = true := by
  decide +kernel
def t97042 : CertTree := (.conflictDup 4 6 8 10)
theorem t97042_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,0,5,10,6,2] [] [] t97042 = true := by
  decide +kernel
def t97041 : CertTree := (.branch false t135293 [(2,t135294),(3,t135295),(8,t135296)])
theorem t97041_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,10,5,0,6,2] [] [] t97041 = true := by
  dsimp only [t97041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135293_ok,t135294_ok,t135295_ok,t135296_ok]
  decide +kernel
def t97040 : CertTree := (.branch false t135289 [(2,t135290),(6,t135291),(8,t135292)])
theorem t97040_ok : checkTreeNode 12 85 11 [1,3,0,10,7,9,0,5,0,6,2] [] [] t97040 = true := by
  dsimp only [t97040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135289_ok,t135290_ok,t135291_ok,t135292_ok]
  decide +kernel
def t97039 : CertTree := (.branch false t135285 [(3,t135286),(6,t135287),(8,t135288)])
theorem t97039_ok : checkTreeNode 12 85 11 [1,3,10,0,7,9,0,5,0,6,2] [] [] t97039 = true := by
  dsimp only [t97039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135285_ok,t135286_ok,t135287_ok,t135288_ok]
  decide +kernel
def t97038 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97038_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,0,5,0,6,2] [10] [] t97038 = true := by
  decide +kernel
def t97037 : CertTree := (.conflictDup 3 5 8 10)
theorem t97037_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,0,5,10,6,2] [] [] t97037 = true := by
  decide +kernel
def t97036 : CertTree := (.branch false t135281 [(2,t135282),(5,t135283),(8,t135284)])
theorem t97036_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,10,5,0,6,2] [] [] t97036 = true := by
  dsimp only [t97036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135281_ok,t135282_ok,t135283_ok,t135284_ok]
  decide +kernel
def t97035 : CertTree := (.branch false t135277 [(2,t135278),(6,t135279),(8,t135280)])
theorem t97035_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,0,5,0,6,2] [] [] t97035 = true := by
  dsimp only [t97035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135277_ok,t135278_ok,t135279_ok,t135280_ok]
  decide +kernel
def t97034 : CertTree := (.branch false t135273 [(5,t135274),(6,t135275),(8,t135276)])
theorem t97034_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,0,5,0,6,2] [] [] t97034 = true := by
  dsimp only [t97034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135273_ok,t135274_ok,t135275_ok,t135276_ok]
  decide +kernel
def t97033 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97033_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,0,5,0,6,2] [10] [] t97033 = true := by
  decide +kernel
def t97032 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t97032_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,0,5,10,6,2] [] [] t97032 = true := by
  decide +kernel
def t97031 : CertTree := (.branch false t135269 [(3,t135270),(5,t135271),(8,t135272)])
theorem t97031_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,10,5,0,6,2] [] [] t97031 = true := by
  dsimp only [t97031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135269_ok,t135270_ok,t135271_ok,t135272_ok]
  decide +kernel
def t97030 : CertTree := (.branch false t135265 [(3,t135266),(6,t135267),(8,t135268)])
theorem t97030_ok : checkTreeNode 12 85 11 [1,3,9,0,7,10,0,5,0,6,2] [] [] t97030 = true := by
  dsimp only [t97030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135265_ok,t135266_ok,t135267_ok,t135268_ok]
  decide +kernel
def t97029 : CertTree := (.branch false t135261 [(5,t135262),(6,t135263),(8,t135264)])
theorem t97029_ok : checkTreeNode 12 85 11 [1,3,9,10,7,0,0,5,0,6,2] [] [] t97029 = true := by
  dsimp only [t97029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135261_ok,t135262_ok,t135263_ok,t135264_ok]
  decide +kernel
def t97028 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t97028_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,0,5,0,6,2] [10] [] t97028 = true := by
  decide +kernel
def t59498 : CertTree := (.branch false t97073 [(2,t97074),(3,t97075),(4,t97076),(6,t97077)])
theorem t59498_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,0,5,9,6,2] [] [] t59498 = true := by
  dsimp only [t59498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97073_ok,t97074_ok,t97075_ok,t97076_ok,t97077_ok]
  decide +kernel
def t59497 : CertTree := (.branch false t97068 [(2,t97069),(3,t97070),(4,t97071),(8,t97072)])
theorem t59497_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,9,5,0,6,2] [] [] t59497 = true := by
  dsimp only [t59497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97068_ok,t97069_ok,t97070_ok,t97071_ok,t97072_ok]
  decide +kernel
def t59496 : CertTree := (.branch false t97063 [(2,t97064),(3,t97065),(6,t97066),(8,t97067)])
theorem t59496_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,0,5,0,6,2] [] [] t59496 = true := by
  dsimp only [t59496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97063_ok,t97064_ok,t97065_ok,t97066_ok,t97067_ok]
  decide +kernel
def t59495 : CertTree := (.branch false t97058 [(2,t97059),(4,t97060),(6,t97061),(8,t97062)])
theorem t59495_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,0,5,0,6,2] [] [] t59495 = true := by
  dsimp only [t59495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97058_ok,t97059_ok,t97060_ok,t97061_ok,t97062_ok]
  decide +kernel
def t59494 : CertTree := (.branch false t97053 [(3,t97054),(4,t97055),(6,t97056),(8,t97057)])
theorem t59494_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,0,5,0,6,2] [] [] t59494 = true := by
  dsimp only [t59494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97053_ok,t97054_ok,t97055_ok,t97056_ok,t97057_ok]
  decide +kernel
def t59493 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t59493_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,0,5,0,6,2] [9] [] t59493 = true := by
  decide +kernel
def t59492 : CertTree := (.branch false t97048 [(2,t97049),(3,t97050),(5,t97051),(6,t97052)])
theorem t59492_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,0,5,9,6,2] [] [] t59492 = true := by
  dsimp only [t59492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97048_ok,t97049_ok,t97050_ok,t97051_ok,t97052_ok]
  decide +kernel
def t59491 : CertTree := (.branch false t97043 [(2,t97044),(3,t97045),(5,t97046),(8,t97047)])
theorem t59491_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,9,5,0,6,2] [] [] t59491 = true := by
  dsimp only [t59491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97043_ok,t97044_ok,t97045_ok,t97046_ok,t97047_ok]
  decide +kernel
def t59490 : CertTree := (.branch false t97038 [(2,t97039),(3,t97040),(6,t97041),(8,t97042)])
theorem t59490_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,0,5,0,6,2] [] [] t59490 = true := by
  dsimp only [t59490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97038_ok,t97039_ok,t97040_ok,t97041_ok,t97042_ok]
  decide +kernel
def t59489 : CertTree := (.branch false t97033 [(2,t97034),(5,t97035),(6,t97036),(8,t97037)])
theorem t59489_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,0,5,0,6,2] [] [] t59489 = true := by
  dsimp only [t59489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97033_ok,t97034_ok,t97035_ok,t97036_ok,t97037_ok]
  decide +kernel
def t59488 : CertTree := (.branch false t97028 [(3,t97029),(5,t97030),(6,t97031),(8,t97032)])
theorem t59488_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,0,5,0,6,2] [] [] t59488 = true := by
  dsimp only [t59488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97028_ok,t97029_ok,t97030_ok,t97031_ok,t97032_ok]
  decide +kernel
def t59487 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59487_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,0,5,0,6,2] [9] [] t59487 = true := by
  decide +kernel
def t31497 : CertTree := (.branch false t59493 [(2,t59494),(3,t59495),(4,t59496),(6,t59497),(8,t59498)])
theorem t31497_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,5,0,6,2] [] [] t31497 = true := by
  dsimp only [t31497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59493_ok,t59494_ok,t59495_ok,t59496_ok,t59497_ok,t59498_ok]
  decide +kernel
def t31496 : CertTree := (.branch false t59487 [(2,t59488),(3,t59489),(5,t59490),(6,t59491),(8,t59492)])
theorem t31496_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,5,0,6,2] [] [] t31496 = true := by
  dsimp only [t31496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59487_ok,t59488_ok,t59489_ok,t59490_ok,t59491_ok,t59492_ok]
  decide +kernel
def t15670 : CertTree := (.advance 9 11 t31497)
theorem t15670_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,0,5,0,6,2] [] [] t15670 = true := by
  dsimp only [t15670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31497_ok]
  decide +kernel
def t15669 : CertTree := (.advance 9 11 t31496)
theorem t15669_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,0,5,0,6,2] [] [] t15669 = true := by
  dsimp only [t15669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31496_ok]
  decide +kernel
end Pure12L85
