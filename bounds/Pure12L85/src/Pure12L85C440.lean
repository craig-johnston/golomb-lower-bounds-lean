import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186681 : CertTree := (.conflictDup 4 7 7 10)
theorem t186681_ok : checkTreeNode 12 85 14 [1,2,0,9,6,8,10,13,4,7,5] [] [] t186681 = true := by
  decide +kernel
def t186680 : CertTree := (.conflictDup 0 3 8 11)
theorem t186680_ok : checkTreeNode 12 85 14 [1,2,13,9,6,8,10,0,4,7,5] [] [] t186680 = true := by
  decide +kernel
def t186679 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186679_ok : checkTreeNode 12 85 14 [1,2,0,9,6,8,10,0,4,7,5] [13] [] t186679 = true := by
  decide +kernel
def t186678 : CertTree := (.conflictDup 3 6 6 8)
theorem t186678_ok : checkTreeNode 12 85 14 [1,2,0,8,6,9,10,13,4,7,5] [] [] t186678 = true := by
  decide +kernel
def t186677 : CertTree := (.conflictDup 0 3 8 11)
theorem t186677_ok : checkTreeNode 12 85 14 [1,2,13,8,6,9,10,0,4,7,5] [] [] t186677 = true := by
  decide +kernel
def t186676 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186676_ok : checkTreeNode 12 85 14 [1,2,0,8,6,9,10,0,4,7,5] [13] [] t186676 = true := by
  decide +kernel
def t157888 : CertTree := (.branch false t186679 [(2,t186680),(7,t186681)])
theorem t157888_ok : checkTreeNode 12 85 13 [1,2,0,9,6,8,10,0,4,7,5] [] [] t157888 = true := by
  dsimp only [t157888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186679_ok,t186680_ok,t186681_ok]
  decide +kernel
def t157887 : CertTree := (.branch false t186676 [(2,t186677),(7,t186678)])
theorem t157887_ok : checkTreeNode 12 85 13 [1,2,0,8,6,9,10,0,4,7,5] [] [] t157887 = true := by
  dsimp only [t157887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186676_ok,t186677_ok,t186678_ok]
  decide +kernel
def t157886 : CertTree := (.conflictDup 5 7 8 10)
theorem t157886_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,7,0,4,12,5] [] [] t157886 = true := by
  decide +kernel
def t157885 : CertTree := (.conflictDup 5 7 7 9)
theorem t157885_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,7,12,4,0,5] [] [] t157885 = true := by
  decide +kernel
def t157884 : CertTree := (.conflictDup 1 4 4 7)
theorem t157884_ok : checkTreeNode 12 85 13 [1,2,8,12,6,9,7,0,4,0,5] [] [] t157884 = true := by
  decide +kernel
def t157883 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t157883_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,7,0,4,0,5] [12] [] t157883 = true := by
  decide +kernel
def t118049 : CertTree := (.advance 9 11 t157888)
theorem t118049_ok : checkTreeNode 12 85 12 [1,2,0,9,6,8,10,0,4,7,5] [] [] t118049 = true := by
  dsimp only [t118049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157888_ok]
  decide +kernel
def t118048 : CertTree := (.advance 9 11 t157887)
theorem t118048_ok : checkTreeNode 12 85 12 [1,2,0,8,6,9,10,0,4,7,5] [] [] t118048 = true := by
  dsimp only [t118048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157887_ok]
  decide +kernel
def t118047 : CertTree := (.branch false t157883 [(3,t157884),(7,t157885),(9,t157886)])
theorem t118047_ok : checkTreeNode 12 85 12 [1,2,8,0,6,9,7,0,4,0,5] [] [] t118047 = true := by
  dsimp only [t118047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157883_ok,t157884_ok,t157885_ok,t157886_ok]
  decide +kernel
def t80505 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t80505_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,8,10,4,7,5] [] [] t80505 = true := by
  decide +kernel
def t80504 : CertTree := (.conflictDup 3 5 8 11)
theorem t80504_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,8,0,4,7,5] [] [] t80504 = true := by
  decide +kernel
def t80503 : CertTree := (.conflictDup 1 3 9 11)
theorem t80503_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,8,0,4,7,5] [] [] t80503 = true := by
  decide +kernel
def t80502 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80502_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,8,0,4,7,5] [10] [] t80502 = true := by
  decide +kernel
def t80501 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t80501_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,8,10,4,7,5] [] [] t80501 = true := by
  decide +kernel
def t80500 : CertTree := (.conflictDup 4 6 8 11)
theorem t80500_ok : checkTreeNode 12 85 11 [1,2,0,9,6,10,8,0,4,7,5] [] [] t80500 = true := by
  decide +kernel
def t80499 : CertTree := (.conflictDup 1 3 9 11)
theorem t80499_ok : checkTreeNode 12 85 11 [1,2,10,9,6,0,8,0,4,7,5] [] [] t80499 = true := by
  decide +kernel
def t80498 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80498_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,8,0,4,7,5] [10] [] t80498 = true := by
  decide +kernel
def t80497 : CertTree := (.conflictDup 4 6 7 9)
theorem t80497_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,9,10,4,7,5] [] [] t80497 = true := by
  decide +kernel
def t80496 : CertTree := (.conflictDup 3 5 8 11)
theorem t80496_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,9,0,4,7,5] [] [] t80496 = true := by
  decide +kernel
def t80495 : CertTree := (.conflictDup 1 3 9 11)
theorem t80495_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,9,0,4,7,5] [] [] t80495 = true := by
  decide +kernel
def t80494 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80494_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,9,0,4,7,5] [10] [] t80494 = true := by
  decide +kernel
def t80493 : CertTree := (.conflictDup 4 6 7 9)
theorem t80493_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,10,4,7,5] [] [] t80493 = true := by
  decide +kernel
def t80492 : CertTree := (.advance 8 10 t118049)
theorem t80492_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,10,0,4,7,5] [] [] t80492 = true := by
  dsimp only [t80492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118049_ok]
  decide +kernel
def t80491 : CertTree := (.conflictDup 1 3 9 11)
theorem t80491_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,0,0,4,7,5] [] [] t80491 = true := by
  decide +kernel
def t80490 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80490_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,0,4,7,5] [10] [] t80490 = true := by
  decide +kernel
def t80489 : CertTree := (.conflictDup 3 5 7 9)
theorem t80489_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,9,10,4,7,5] [] [] t80489 = true := by
  decide +kernel
def t80488 : CertTree := (.conflictDup 4 6 8 11)
theorem t80488_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,9,0,4,7,5] [] [] t80488 = true := by
  decide +kernel
def t80487 : CertTree := (.conflictDup 1 3 9 11)
theorem t80487_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,9,0,4,7,5] [] [] t80487 = true := by
  decide +kernel
def t80486 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80486_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,9,0,4,7,5] [10] [] t80486 = true := by
  decide +kernel
def t80485 : CertTree := (.conflictDup 3 5 7 9)
theorem t80485_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,10,4,7,5] [] [] t80485 = true := by
  decide +kernel
def t80484 : CertTree := (.advance 8 10 t118048)
theorem t80484_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,10,0,4,7,5] [] [] t80484 = true := by
  dsimp only [t80484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118048_ok]
  decide +kernel
def t80483 : CertTree := (.conflictDup 1 3 9 11)
theorem t80483_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,0,0,4,7,5] [] [] t80483 = true := by
  decide +kernel
def t80482 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80482_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,0,4,7,5] [10] [] t80482 = true := by
  decide +kernel
def t80481 : CertTree := (.conflictDup 3 5 9 11)
theorem t80481_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,7,4,10,5] [] [] t80481 = true := by
  decide +kernel
def t80480 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t80480_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,10,7,4,0,5] [] [] t80480 = true := by
  decide +kernel
def t80479 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t80479_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,0,7,4,0,5] [] [] t80479 = true := by
  decide +kernel
def t80478 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t80478_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,0,7,4,0,5] [10] [] t80478 = true := by
  decide +kernel
def t80477 : CertTree := (.conflictDup 4 6 9 11)
theorem t80477_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,7,4,10,5] [] [] t80477 = true := by
  decide +kernel
def t80476 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t80476_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,10,7,4,0,5] [] [] t80476 = true := by
  decide +kernel
def t80475 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t80475_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,0,7,4,0,5] [] [] t80475 = true := by
  decide +kernel
def t80474 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t80474_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,0,7,4,0,5] [10] [] t80474 = true := by
  decide +kernel
def t80473 : CertTree := (.conflictDup 6 8 8 11)
theorem t80473_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,7,10,4,8,5] [] [] t80473 = true := by
  decide +kernel
def t80472 : CertTree := (.conflictDup 3 5 5 7)
theorem t80472_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,7,0,4,8,5] [] [] t80472 = true := by
  decide +kernel
def t80471 : CertTree := (.conflictDup 0 3 9 11)
theorem t80471_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,7,0,4,8,5] [] [] t80471 = true := by
  decide +kernel
def t80470 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80470_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,7,0,4,8,5] [10] [] t80470 = true := by
  decide +kernel
def t80469 : CertTree := (.conflictDup 6 8 8 11)
theorem t80469_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,7,10,4,8,5] [] [] t80469 = true := by
  decide +kernel
def t80468 : CertTree := (.conflictDup 5 7 8 11)
theorem t80468_ok : checkTreeNode 12 85 11 [1,2,0,9,6,10,7,0,4,8,5] [] [] t80468 = true := by
  decide +kernel
def t80467 : CertTree := (.conflictDup 0 3 9 11)
theorem t80467_ok : checkTreeNode 12 85 11 [1,2,10,9,6,0,7,0,4,8,5] [] [] t80467 = true := by
  decide +kernel
def t80466 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80466_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,7,0,4,8,5] [10] [] t80466 = true := by
  decide +kernel
def t80465 : CertTree := (.conflictDup 5 7 9 11)
theorem t80465_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,7,0,4,10,5] [] [] t80465 = true := by
  decide +kernel
def t80464 : CertTree := (.conflictDup 4 6 7 9)
theorem t80464_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,7,10,4,0,5] [] [] t80464 = true := by
  decide +kernel
def t80463 : CertTree := (.conflictDup 1 4 4 7)
theorem t80463_ok : checkTreeNode 12 85 11 [1,2,9,10,6,8,7,0,4,0,5] [] [] t80463 = true := by
  decide +kernel
def t80462 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t80462_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,7,0,4,0,5] [10] [] t80462 = true := by
  decide +kernel
def t80461 : CertTree := (.conflictDup 4 6 9 11)
theorem t80461_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,7,0,4,10,5] [] [] t80461 = true := by
  decide +kernel
def t80460 : CertTree := (.conflictDup 3 5 7 9)
theorem t80460_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,7,10,4,0,5] [] [] t80460 = true := by
  decide +kernel
def t80459 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t80459_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,7,0,4,0,5] [] [] t80459 = true := by
  decide +kernel
def t80458 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80458_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,7,0,4,0,5] [10] [] t80458 = true := by
  decide +kernel
def t80457 : CertTree := (.advance 0 3 t118047)
theorem t80457_ok : checkTreeNode 12 85 11 [1,2,8,0,6,9,7,0,4,0,5] [] [] t80457 = true := by
  dsimp only [t80457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118047_ok]
  decide +kernel
def t80456 : CertTree := (.conflictDup 3 5 9 11)
theorem t80456_ok : checkTreeNode 12 85 11 [1,2,0,9,6,7,0,8,4,10,5] [] [] t80456 = true := by
  decide +kernel
def t80455 : CertTree := (.conflictDup 3 6 6 9)
theorem t80455_ok : checkTreeNode 12 85 11 [1,2,0,9,6,7,10,8,4,0,5] [] [] t80455 = true := by
  decide +kernel
def t80454 : CertTree := (.conflictDup 1 3 7 9)
theorem t80454_ok : checkTreeNode 12 85 11 [1,2,10,9,6,7,0,8,4,0,5] [] [] t80454 = true := by
  decide +kernel
def t80453 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t80453_ok : checkTreeNode 12 85 11 [1,2,0,9,6,7,0,8,4,0,5] [10] [] t80453 = true := by
  decide +kernel
def t80452 : CertTree := (.conflictDup 3 5 8 10)
theorem t80452_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,9,0,4,10,5] [] [] t80452 = true := by
  decide +kernel
def t80451 : CertTree := (.conflictDup 3 5 7 9)
theorem t80451_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,9,10,4,0,5] [] [] t80451 = true := by
  decide +kernel
def t80450 : CertTree := (.conflictDup 0 3 4 6)
theorem t80450_ok : checkTreeNode 12 85 11 [1,2,10,8,6,7,9,0,4,0,5] [] [] t80450 = true := by
  decide +kernel
def t80449 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80449_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,9,0,4,0,5] [10] [] t80449 = true := by
  decide +kernel
def t80448 : CertTree := (.conflictDup 4 6 9 11)
theorem t80448_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,8,0,4,10,5] [] [] t80448 = true := by
  decide +kernel
def t80447 : CertTree := (.conflictDup 3 6 6 9)
theorem t80447_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,8,10,4,0,5] [] [] t80447 = true := by
  decide +kernel
def t80446 : CertTree := (.conflictDup 2 4 5 7)
theorem t80446_ok : checkTreeNode 12 85 11 [1,2,10,7,6,9,8,0,4,0,5] [] [] t80446 = true := by
  decide +kernel
def t80445 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80445_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,8,0,4,0,5] [10] [] t80445 = true := by
  decide +kernel
def t80444 : CertTree := (.conflictDup 4 6 8 10)
theorem t80444_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,9,0,4,10,5] [] [] t80444 = true := by
  decide +kernel
def t80443 : CertTree := (.conflictDup 4 6 7 9)
theorem t80443_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,9,10,4,0,5] [] [] t80443 = true := by
  decide +kernel
def t80442 : CertTree := (.conflictDup 2 4 5 7)
theorem t80442_ok : checkTreeNode 12 85 11 [1,2,10,7,6,8,9,0,4,0,5] [] [] t80442 = true := by
  decide +kernel
def t80441 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t80441_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,9,0,4,0,5] [10] [] t80441 = true := by
  decide +kernel
def t44692 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44692_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,9,4,7,5] [] [] t44692 = true := by
  decide +kernel
def t44691 : CertTree := (.branch false t80502 [(2,t80503),(3,t80504),(7,t80505)])
theorem t44691_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,8,0,4,7,5] [] [] t44691 = true := by
  dsimp only [t44691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80502_ok,t80503_ok,t80504_ok,t80505_ok]
  decide +kernel
def t44690 : CertTree := (.branch false t80498 [(2,t80499),(5,t80500),(7,t80501)])
theorem t44690_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,8,0,4,7,5] [] [] t44690 = true := by
  dsimp only [t44690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80498_ok,t80499_ok,t80500_ok,t80501_ok]
  decide +kernel
def t44689 : CertTree := (.conflictDup 0 3 9 11)
theorem t44689_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,8,0,4,7,5] [] [] t44689 = true := by
  decide +kernel
def t44688 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44688_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,0,4,7,5] [9] [] t44688 = true := by
  decide +kernel
def t44687 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t44687_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,9,4,7,5] [] [] t44687 = true := by
  decide +kernel
def t44686 : CertTree := (.branch false t80494 [(2,t80495),(3,t80496),(7,t80497)])
theorem t44686_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,0,4,7,5] [] [] t44686 = true := by
  dsimp only [t44686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80494_ok,t80495_ok,t80496_ok,t80497_ok]
  decide +kernel
def t44685 : CertTree := (.branch false t80490 [(2,t80491),(6,t80492),(7,t80493)])
theorem t44685_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,0,4,7,5] [] [] t44685 = true := by
  dsimp only [t44685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80490_ok,t80491_ok,t80492_ok,t80493_ok]
  decide +kernel
def t44684 : CertTree := (.conflictDup 0 3 9 11)
theorem t44684_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,0,4,7,5] [] [] t44684 = true := by
  decide +kernel
def t44683 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t44683_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,0,4,7,5] [9] [] t44683 = true := by
  decide +kernel
def t44682 : CertTree := (.dual 10002 [(1667,p 0x133c6314318824418820c2),(3333,p 0x1e318c)] [])
theorem t44682_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,9,4,7,5] [] [] t44682 = true := by
  decide +kernel
def t44681 : CertTree := (.branch false t80486 [(2,t80487),(5,t80488),(7,t80489)])
theorem t44681_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,9,0,4,7,5] [] [] t44681 = true := by
  dsimp only [t44681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80486_ok,t80487_ok,t80488_ok,t80489_ok]
  decide +kernel
def t44680 : CertTree := (.branch false t80482 [(2,t80483),(6,t80484),(7,t80485)])
theorem t44680_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,0,0,4,7,5] [] [] t44680 = true := by
  dsimp only [t44680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80482_ok,t80483_ok,t80484_ok,t80485_ok]
  decide +kernel
def t44679 : CertTree := (.conflictDup 0 3 9 11)
theorem t44679_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,0,0,4,7,5] [] [] t44679 = true := by
  decide +kernel
def t44678 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t44678_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,0,4,7,5] [9] [] t44678 = true := by
  decide +kernel
def t44677 : CertTree := (.conflictDup 4 6 9 11)
theorem t44677_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,7,4,9,5] [] [] t44677 = true := by
  decide +kernel
def t44676 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t44676_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,9,7,4,0,5] [] [] t44676 = true := by
  decide +kernel
def t44675 : CertTree := (.branch false t80478 [(2,t80479),(6,t80480),(9,t80481)])
theorem t44675_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,0,7,4,0,5] [] [] t44675 = true := by
  dsimp only [t44675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80478_ok,t80479_ok,t80480_ok,t80481_ok]
  decide +kernel
def t44674 : CertTree := (.conflictDup 1 3 7 9)
theorem t44674_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,0,7,4,0,5] [] [] t44674 = true := by
  decide +kernel
def t44673 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t44673_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,7,4,0,5] [9] [] t44673 = true := by
  decide +kernel
def t44672 : CertTree := (.conflictDup 3 5 9 11)
theorem t44672_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,7,4,9,5] [] [] t44672 = true := by
  decide +kernel
def t44671 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t44671_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,9,7,4,0,5] [] [] t44671 = true := by
  decide +kernel
def t44670 : CertTree := (.branch false t80474 [(2,t80475),(6,t80476),(9,t80477)])
theorem t44670_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,0,7,4,0,5] [] [] t44670 = true := by
  dsimp only [t44670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80474_ok,t80475_ok,t80476_ok,t80477_ok]
  decide +kernel
def t44669 : CertTree := (.conflictDup 1 3 7 9)
theorem t44669_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,0,7,4,0,5] [] [] t44669 = true := by
  decide +kernel
def t44668 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t44668_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,7,4,0,5] [9] [] t44668 = true := by
  decide +kernel
def t44667 : CertTree := (.conflictDup 7 9 9 11)
theorem t44667_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,9,4,8,5] [] [] t44667 = true := by
  decide +kernel
def t44666 : CertTree := (.branch false t80470 [(2,t80471),(3,t80472),(7,t80473)])
theorem t44666_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,7,0,4,8,5] [] [] t44666 = true := by
  dsimp only [t44666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80470_ok,t80471_ok,t80472_ok,t80473_ok]
  decide +kernel
def t44665 : CertTree := (.branch false t80466 [(2,t80467),(5,t80468),(7,t80469)])
theorem t44665_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,7,0,4,8,5] [] [] t44665 = true := by
  dsimp only [t44665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80466_ok,t80467_ok,t80468_ok,t80469_ok]
  decide +kernel
def t44664 : CertTree := (.conflictDup 0 3 8 10)
theorem t44664_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,7,0,4,8,5] [] [] t44664 = true := by
  decide +kernel
def t44663 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44663_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,0,4,8,5] [9] [] t44663 = true := by
  decide +kernel
def t44662 : CertTree := (.conflictDup 4 6 9 11)
theorem t44662_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,0,4,9,5] [] [] t44662 = true := by
  decide +kernel
def t44661 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t44661_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,9,4,0,5] [] [] t44661 = true := by
  decide +kernel
def t44660 : CertTree := (.conflictDup 3 5 5 7)
theorem t44660_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,7,0,4,0,5] [] [] t44660 = true := by
  decide +kernel
def t44659 : CertTree := (.branch false t80462 [(3,t80463),(7,t80464),(9,t80465)])
theorem t44659_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,7,0,4,0,5] [] [] t44659 = true := by
  dsimp only [t44659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80462_ok,t80463_ok,t80464_ok,t80465_ok]
  decide +kernel
def t44658 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44658_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,0,4,0,5] [9] [] t44658 = true := by
  decide +kernel
def t44657 : CertTree := (.conflictDup 3 5 9 11)
theorem t44657_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,7,0,4,9,5] [] [] t44657 = true := by
  decide +kernel
def t44656 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t44656_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,7,9,4,0,5] [] [] t44656 = true := by
  decide +kernel
def t44655 : CertTree := (.branch false t80458 [(2,t80459),(7,t80460),(9,t80461)])
theorem t44655_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,7,0,4,0,5] [] [] t44655 = true := by
  dsimp only [t44655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80458_ok,t80459_ok,t80460_ok,t80461_ok]
  decide +kernel
def t44654 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44654_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,7,0,4,0,5] [] [] t44654 = true := by
  decide +kernel
def t44653 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44653_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,7,0,4,0,5] [9] [] t44653 = true := by
  decide +kernel
def t44652 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t44652_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,7,0,4,9,5] [] [] t44652 = true := by
  decide +kernel
def t44651 : CertTree := (.dual 20 [(2,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0x2e5a923c63142908)] [])
theorem t44651_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,7,9,4,0,5] [] [] t44651 = true := by
  decide +kernel
def t44650 : CertTree := (.advance 1 3 t80457)
theorem t44650_ok : checkTreeNode 12 85 10 [1,2,8,0,6,9,7,0,4,0,5] [] [] t44650 = true := by
  dsimp only [t44650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80457_ok]
  decide +kernel
def t44649 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44649_ok : checkTreeNode 12 85 10 [1,2,8,9,6,0,7,0,4,0,5] [] [] t44649 = true := by
  decide +kernel
def t44648 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t44648_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,7,0,4,0,5] [9] [] t44648 = true := by
  decide +kernel
def t44647 : CertTree := (.conflictDup 4 6 8 10)
theorem t44647_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,8,4,9,5] [] [] t44647 = true := by
  decide +kernel
def t44646 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t44646_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,9,8,4,0,5] [] [] t44646 = true := by
  decide +kernel
def t44645 : CertTree := (.branch false t80453 [(2,t80454),(6,t80455),(9,t80456)])
theorem t44645_ok : checkTreeNode 12 85 10 [1,2,0,9,6,7,0,8,4,0,5] [] [] t44645 = true := by
  dsimp only [t44645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80453_ok,t80454_ok,t80455_ok,t80456_ok]
  decide +kernel
def t44644 : CertTree := (.conflictDup 0 3 7 9)
theorem t44644_ok : checkTreeNode 12 85 10 [1,2,9,0,6,7,0,8,4,0,5] [] [] t44644 = true := by
  decide +kernel
def t44643 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t44643_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,8,4,0,5] [9] [] t44643 = true := by
  decide +kernel
def t44642 : CertTree := (.conflictDup 4 6 8 10)
theorem t44642_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,8,0,4,9,5] [] [] t44642 = true := by
  decide +kernel
def t44641 : CertTree := (.conflictDup 4 6 7 9)
theorem t44641_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,8,9,4,0,5] [] [] t44641 = true := by
  decide +kernel
def t44640 : CertTree := (.conflictDup 3 5 5 7)
theorem t44640_ok : checkTreeNode 12 85 10 [1,2,0,9,6,7,8,0,4,0,5] [] [] t44640 = true := by
  decide +kernel
def t44639 : CertTree := (.dual 16 [(1,p 0xb96a497290712830941478c41862083102),(2,p 0xb94a4894202108),(1,p 0xb94a4884202108)] [])
theorem t44639_ok : checkTreeNode 12 85 10 [1,2,9,0,6,7,8,0,4,0,5] [] [] t44639 = true := by
  decide +kernel
def t44638 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44638_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,8,0,4,0,5] [9] [] t44638 = true := by
  decide +kernel
def t44637 : CertTree := (.conflictDup 3 5 9 11)
theorem t44637_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,0,4,9,5] [] [] t44637 = true := by
  decide +kernel
def t44636 : CertTree := (.conflictDup 4 6 7 9)
theorem t44636_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,9,4,0,5] [] [] t44636 = true := by
  decide +kernel
def t44635 : CertTree := (.branch false t80449 [(2,t80450),(7,t80451),(9,t80452)])
theorem t44635_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,9,0,4,0,5] [] [] t44635 = true := by
  dsimp only [t44635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80449_ok,t80450_ok,t80451_ok,t80452_ok]
  decide +kernel
def t44634 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t44634_ok : checkTreeNode 12 85 10 [1,2,9,8,6,7,0,0,4,0,5] [] [] t44634 = true := by
  decide +kernel
def t44633 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t44633_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,0,4,0,5] [9] [] t44633 = true := by
  decide +kernel
def t44632 : CertTree := (.conflictDup 3 5 8 10)
theorem t44632_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,0,8,4,9,5] [] [] t44632 = true := by
  decide +kernel
def t44631 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t44631_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,9,8,4,0,5] [] [] t44631 = true := by
  decide +kernel
def t44630 : CertTree := (.dual 9999 [(833,p 0xb96a48b520a92730839439c82c518828c2),(278,p 0x5cb5245a904c839839ca2c518828c2)] [])
theorem t44630_ok : checkTreeNode 12 85 10 [1,2,0,7,6,9,0,8,4,0,5] [] [] t44630 = true := by
  decide +kernel
def t44629 : CertTree := (.conflictDup 0 3 7 9)
theorem t44629_ok : checkTreeNode 12 85 10 [1,2,9,7,6,0,0,8,4,0,5] [] [] t44629 = true := by
  decide +kernel
def t44628 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t44628_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,0,8,4,0,5] [9] [] t44628 = true := by
  decide +kernel
def t44627 : CertTree := (.conflictDup 3 5 8 10)
theorem t44627_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,8,0,4,9,5] [] [] t44627 = true := by
  decide +kernel
def t44626 : CertTree := (.conflictDup 3 5 7 9)
theorem t44626_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,8,9,4,0,5] [] [] t44626 = true := by
  decide +kernel
def t44625 : CertTree := (.branch false t80445 [(2,t80446),(7,t80447),(9,t80448)])
theorem t44625_ok : checkTreeNode 12 85 10 [1,2,0,7,6,9,8,0,4,0,5] [] [] t44625 = true := by
  dsimp only [t44625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80445_ok,t80446_ok,t80447_ok,t80448_ok]
  decide +kernel
def t44624 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44624_ok : checkTreeNode 12 85 10 [1,2,9,7,6,0,8,0,4,0,5] [] [] t44624 = true := by
  decide +kernel
def t44623 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44623_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,8,0,4,0,5] [9] [] t44623 = true := by
  decide +kernel
def t44622 : CertTree := (.conflictDup 4 6 9 11)
theorem t44622_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,0,4,9,5] [] [] t44622 = true := by
  decide +kernel
def t44621 : CertTree := (.conflictDup 3 5 7 9)
theorem t44621_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,9,4,0,5] [] [] t44621 = true := by
  decide +kernel
def t44620 : CertTree := (.branch false t80441 [(2,t80442),(7,t80443),(9,t80444)])
theorem t44620_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,9,0,4,0,5] [] [] t44620 = true := by
  dsimp only [t44620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80441_ok,t80442_ok,t80443_ok,t80444_ok]
  decide +kernel
def t44619 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t44619_ok : checkTreeNode 12 85 10 [1,2,9,7,6,8,0,0,4,0,5] [] [] t44619 = true := by
  decide +kernel
def t44618 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t44618_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,0,4,0,5] [9] [] t44618 = true := by
  decide +kernel
def t22676 : CertTree := (.conflictDup 7 9 9 11)
theorem t22676_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,8,4,7,5] [] [] t22676 = true := by
  decide +kernel
def t22675 : CertTree := (.branch false t44688 [(2,t44689),(3,t44690),(5,t44691),(7,t44692)])
theorem t22675_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,0,4,7,5] [] [] t22675 = true := by
  dsimp only [t22675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44688_ok,t44689_ok,t44690_ok,t44691_ok,t44692_ok]
  decide +kernel
def t22674 : CertTree := (.branch false t44683 [(2,t44684),(3,t44685),(6,t44686),(7,t44687)])
theorem t22674_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,0,4,7,5] [] [] t22674 = true := by
  dsimp only [t22674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44683_ok,t44684_ok,t44685_ok,t44686_ok,t44687_ok]
  decide +kernel
def t22673 : CertTree := (.branch false t44678 [(2,t44679),(5,t44680),(6,t44681),(7,t44682)])
theorem t22673_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,0,4,7,5] [] [] t22673 = true := by
  dsimp only [t22673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44678_ok,t44679_ok,t44680_ok,t44681_ok,t44682_ok]
  decide +kernel
def t22672 : CertTree := (.conflictDup 0 3 8 10)
theorem t22672_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,0,4,7,5] [] [] t22672 = true := by
  decide +kernel
def t22671 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22671_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,0,4,7,5] [8] [] t22671 = true := by
  decide +kernel
def t22670 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t22670_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,7,4,8,5] [] [] t22670 = true := by
  decide +kernel
def t22669 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t22669_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,7,4,0,5] [] [] t22669 = true := by
  decide +kernel
def t22668 : CertTree := (.branch false t44673 [(2,t44674),(3,t44675),(6,t44676),(9,t44677)])
theorem t22668_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,7,4,0,5] [] [] t22668 = true := by
  dsimp only [t22668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44673_ok,t44674_ok,t44675_ok,t44676_ok,t44677_ok]
  decide +kernel
def t22667 : CertTree := (.branch false t44668 [(2,t44669),(5,t44670),(6,t44671),(9,t44672)])
theorem t22667_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,7,4,0,5] [] [] t22667 = true := by
  dsimp only [t22667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44668_ok,t44669_ok,t44670_ok,t44671_ok,t44672_ok]
  decide +kernel
def t22666 : CertTree := (.conflictDup 0 3 7 9)
theorem t22666_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,7,4,0,5] [] [] t22666 = true := by
  decide +kernel
def t22665 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t22665_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,7,4,0,5] [8] [] t22665 = true := by
  decide +kernel
def t22664 : CertTree := (.branch false t44663 [(2,t44664),(3,t44665),(5,t44666),(7,t44667)])
theorem t22664_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,0,4,8,5] [] [] t22664 = true := by
  dsimp only [t22664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44663_ok,t44664_ok,t44665_ok,t44666_ok,t44667_ok]
  decide +kernel
def t22663 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t22663_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,8,4,0,5] [] [] t22663 = true := by
  decide +kernel
def t22662 : CertTree := (.branch false t44658 [(2,t44659),(3,t44660),(7,t44661),(9,t44662)])
theorem t22662_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,7,0,4,0,5] [] [] t22662 = true := by
  dsimp only [t22662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44658_ok,t44659_ok,t44660_ok,t44661_ok,t44662_ok]
  decide +kernel
def t22661 : CertTree := (.branch false t44653 [(2,t44654),(5,t44655),(7,t44656),(9,t44657)])
theorem t22661_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,7,0,4,0,5] [] [] t22661 = true := by
  dsimp only [t22661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44653_ok,t44654_ok,t44655_ok,t44656_ok,t44657_ok]
  decide +kernel
def t22660 : CertTree := (.branch false t44648 [(3,t44649),(5,t44650),(7,t44651),(9,t44652)])
theorem t22660_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,7,0,4,0,5] [] [] t22660 = true := by
  dsimp only [t22660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44648_ok,t44649_ok,t44650_ok,t44651_ok,t44652_ok]
  decide +kernel
def t22659 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t22659_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,0,4,0,5] [8] [] t22659 = true := by
  decide +kernel
def t22658 : CertTree := (.conflictDup 4 6 9 11)
theorem t22658_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,0,4,8,5] [] [] t22658 = true := by
  decide +kernel
def t22657 : CertTree := (.branch false t44643 [(2,t44644),(3,t44645),(6,t44646),(9,t44647)])
theorem t22657_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,8,4,0,5] [] [] t22657 = true := by
  dsimp only [t22657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44643_ok,t44644_ok,t44645_ok,t44646_ok,t44647_ok]
  decide +kernel
def t22656 : CertTree := (.branch false t44638 [(2,t44639),(3,t44640),(7,t44641),(9,t44642)])
theorem t22656_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,8,0,4,0,5] [] [] t22656 = true := by
  dsimp only [t22656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44638_ok,t44639_ok,t44640_ok,t44641_ok,t44642_ok]
  decide +kernel
def t22655 : CertTree := (.branch false t44633 [(2,t44634),(6,t44635),(7,t44636),(9,t44637)])
theorem t22655_ok : checkTreeNode 12 85 9 [1,2,0,8,6,7,0,0,4,0,5] [] [] t22655 = true := by
  dsimp only [t22655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44633_ok,t44634_ok,t44635_ok,t44636_ok,t44637_ok]
  decide +kernel
def t22654 : CertTree := (.dual 16 [(1,p 0x172d492ea92730839478c41862083102),(3,p 0xb94a4933c73982108)] [])
theorem t22654_ok : checkTreeNode 12 85 9 [1,2,8,0,6,7,0,0,4,0,5] [] [] t22654 = true := by
  decide +kernel
def t22653 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t22653_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,0,4,0,5] [8] [] t22653 = true := by
  decide +kernel
def t22652 : CertTree := (.conflictDup 3 5 9 11)
theorem t22652_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,0,4,8,5] [] [] t22652 = true := by
  decide +kernel
def t22651 : CertTree := (.branch false t44628 [(2,t44629),(5,t44630),(6,t44631),(9,t44632)])
theorem t22651_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,8,4,0,5] [] [] t22651 = true := by
  dsimp only [t22651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44628_ok,t44629_ok,t44630_ok,t44631_ok,t44632_ok]
  decide +kernel
def t22650 : CertTree := (.branch false t44623 [(2,t44624),(5,t44625),(7,t44626),(9,t44627)])
theorem t22650_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,8,0,4,0,5] [] [] t22650 = true := by
  dsimp only [t22650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44623_ok,t44624_ok,t44625_ok,t44626_ok,t44627_ok]
  decide +kernel
def t22649 : CertTree := (.branch false t44618 [(2,t44619),(6,t44620),(7,t44621),(9,t44622)])
theorem t22649_ok : checkTreeNode 12 85 9 [1,2,0,7,6,8,0,0,4,0,5] [] [] t22649 = true := by
  dsimp only [t22649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44618_ok,t44619_ok,t44620_ok,t44621_ok,t44622_ok]
  decide +kernel
def t22648 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t22648_ok : checkTreeNode 12 85 9 [1,2,8,7,6,0,0,0,4,0,5] [] [] t22648 = true := by
  decide +kernel
def t22647 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t22647_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,0,4,0,5] [8] [] t22647 = true := by
  decide +kernel
def t10965 : CertTree := (.branch false t22671 [(2,t22672),(3,t22673),(5,t22674),(6,t22675),(7,t22676)])
theorem t10965_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,4,7,5] [] [] t10965 = true := by
  dsimp only [t10965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22671_ok,t22672_ok,t22673_ok,t22674_ok,t22675_ok,t22676_ok]
  decide +kernel
def t10964 : CertTree := (.branch false t22665 [(2,t22666),(3,t22667),(5,t22668),(6,t22669),(9,t22670)])
theorem t10964_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,7,4,0,5] [] [] t10964 = true := by
  dsimp only [t10964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22665_ok,t22666_ok,t22667_ok,t22668_ok,t22669_ok,t22670_ok]
  decide +kernel
def t10963 : CertTree := (.branch false t22659 [(2,t22660),(3,t22661),(5,t22662),(7,t22663),(9,t22664)])
theorem t10963_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,0,4,0,5] [] [] t10963 = true := by
  dsimp only [t10963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22659_ok,t22660_ok,t22661_ok,t22662_ok,t22663_ok,t22664_ok]
  decide +kernel
def t10962 : CertTree := (.branch false t22653 [(2,t22654),(3,t22655),(6,t22656),(7,t22657),(9,t22658)])
theorem t10962_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,0,4,0,5] [] [] t10962 = true := by
  dsimp only [t10962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22653_ok,t22654_ok,t22655_ok,t22656_ok,t22657_ok,t22658_ok]
  decide +kernel
def t10961 : CertTree := (.branch false t22647 [(2,t22648),(5,t22649),(6,t22650),(7,t22651),(9,t22652)])
theorem t10961_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,0,4,0,5] [] [] t10961 = true := by
  dsimp only [t10961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22647_ok,t22648_ok,t22649_ok,t22650_ok,t22651_ok,t22652_ok]
  decide +kernel
def t10960 : CertTree := (.dual 10000 [(1111,p 0x2e5a925533c731468a41852082902),(4445,p 0xa52889e318c)] [])
theorem t10960_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,0,4,0,5] [] [] t10960 = true := by
  decide +kernel
def t10959 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10959_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,4,0,5] [7] [] t10959 = true := by
  decide +kernel
def t4487 : CertTree := (.branch false t10959 [(2,t10960),(3,t10961),(5,t10962),(6,t10963),(7,t10964),(9,t10965)])
theorem t4487_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,0,0,4,0,5] [] [] t4487 = true := by
  dsimp only [t4487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10959_ok,t10960_ok,t10961_ok,t10962_ok,t10963_ok,t10964_ok,t10965_ok]
  decide +kernel
end Pure12L85
