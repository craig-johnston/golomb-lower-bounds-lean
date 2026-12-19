import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209450 : CertTree := (.conflictDup 6 8 8 11)
theorem t209450_ok : checkTreeNode 12 85 16 [1,7,0,5,9,3,10,11,15,4,2] [] [] t209450 = true := by
  decide +kernel
def t209449 : CertTree := (.conflictDup 1 3 4 7)
theorem t209449_ok : checkTreeNode 12 85 16 [1,7,15,5,9,3,10,11,0,4,2] [] [] t209449 = true := by
  decide +kernel
def t209448 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209448_ok : checkTreeNode 12 85 16 [1,7,0,5,9,3,10,11,0,4,2] [15] [] t209448 = true := by
  decide +kernel
def t205563 : CertTree := (.conflictDup 5 7 8 10)
theorem t205563_ok : checkTreeNode 12 85 15 [1,8,0,5,7,3,14,11,13,4,2] [] [] t205563 = true := by
  decide +kernel
def t205562 : CertTree := (.conflictDup 2 4 8 11)
theorem t205562_ok : checkTreeNode 12 85 15 [1,8,14,5,7,3,0,11,13,4,2] [] [] t205562 = true := by
  decide +kernel
def t205561 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205561_ok : checkTreeNode 12 85 15 [1,8,0,5,7,3,0,11,13,4,2] [14] [] t205561 = true := by
  decide +kernel
def t205560 : CertTree := (.conflictDup 6 8 8 11)
theorem t205560_ok : checkTreeNode 12 85 15 [1,7,0,5,10,3,9,11,14,4,2] [] [] t205560 = true := by
  decide +kernel
def t205559 : CertTree := (.conflictDup 0 3 4 7)
theorem t205559_ok : checkTreeNode 12 85 15 [1,7,14,5,10,3,9,11,0,4,2] [] [] t205559 = true := by
  decide +kernel
def t205558 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205558_ok : checkTreeNode 12 85 15 [1,7,0,5,10,3,9,11,0,4,2] [14] [] t205558 = true := by
  decide +kernel
def t205557 : CertTree := (.branch false t209448 [(2,t209449),(8,t209450)])
theorem t205557_ok : checkTreeNode 12 85 15 [1,7,0,5,9,3,10,11,0,4,2] [] [] t205557 = true := by
  dsimp only [t205557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209448_ok,t209449_ok,t209450_ok]
  decide +kernel
def t205468 : CertTree := (.conflictDup 3 5 7 11)
theorem t205468_ok : checkTreeNode 12 85 15 [1,4,0,11,14,3,9,10,7,6,2] [] [] t205468 = true := by
  decide +kernel
def t205467 : CertTree := (.conflictDup 2 4 7 11)
theorem t205467_ok : checkTreeNode 12 85 15 [1,4,14,11,0,3,9,10,7,6,2] [] [] t205467 = true := by
  decide +kernel
def t205466 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205466_ok : checkTreeNode 12 85 15 [1,4,0,11,0,3,9,10,7,6,2] [14] [] t205466 = true := by
  decide +kernel
def t205465 : CertTree := (.conflictDup 4 7 7 11)
theorem t205465_ok : checkTreeNode 12 85 15 [1,4,0,10,14,3,9,11,7,6,2] [] [] t205465 = true := by
  decide +kernel
def t205464 : CertTree := (.conflictDup 2 4 7 10)
theorem t205464_ok : checkTreeNode 12 85 15 [1,4,14,10,0,3,9,11,7,6,2] [] [] t205464 = true := by
  decide +kernel
def t205463 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205463_ok : checkTreeNode 12 85 15 [1,4,0,10,0,3,9,11,7,6,2] [14] [] t205463 = true := by
  decide +kernel
def t205462 : CertTree := (.conflictDup 4 7 7 11)
theorem t205462_ok : checkTreeNode 12 85 15 [1,4,0,10,9,3,14,11,7,6,2] [] [] t205462 = true := by
  decide +kernel
def t205461 : CertTree := (.conflictDup 2 4 7 10)
theorem t205461_ok : checkTreeNode 12 85 15 [1,4,14,10,9,3,0,11,7,6,2] [] [] t205461 = true := by
  decide +kernel
def t205460 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205460_ok : checkTreeNode 12 85 15 [1,4,0,10,9,3,0,11,7,6,2] [14] [] t205460 = true := by
  decide +kernel
def t195352 : CertTree := (.conflictDup 1 4 7 10)
theorem t195352_ok : checkTreeNode 12 85 14 [1,11,9,5,0,3,7,8,13,4,2] [] [] t195352 = true := by
  decide +kernel
def t195351 : CertTree := (.conflictDup 3 5 5 8)
theorem t195351_ok : checkTreeNode 12 85 14 [1,11,9,5,13,3,7,8,0,4,2] [] [] t195351 = true := by
  decide +kernel
def t195350 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195350_ok : checkTreeNode 12 85 14 [1,11,9,5,0,3,7,8,0,4,2] [13] [] t195350 = true := by
  decide +kernel
def t195349 : CertTree := (.conflictDup 4 7 7 9)
theorem t195349_ok : checkTreeNode 12 85 14 [1,8,0,5,13,3,7,12,11,4,2] [] [] t195349 = true := by
  decide +kernel
def t195348 : CertTree := (.conflictDup 0 4 7 10)
theorem t195348_ok : checkTreeNode 12 85 14 [1,8,13,5,0,3,7,12,11,4,2] [] [] t195348 = true := by
  decide +kernel
def t195347 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195347_ok : checkTreeNode 12 85 14 [1,8,0,5,0,3,7,12,11,4,2] [13] [] t195347 = true := by
  decide +kernel
def t195346 : CertTree := (.conflictDup 3 5 8 10)
theorem t195346_ok : checkTreeNode 12 85 14 [1,8,0,5,12,3,7,11,13,4,2] [] [] t195346 = true := by
  decide +kernel
def t195345 : CertTree := (.conflictDup 2 4 6 8)
theorem t195345_ok : checkTreeNode 12 85 14 [1,8,13,5,12,3,7,11,0,4,2] [] [] t195345 = true := by
  decide +kernel
def t195344 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195344_ok : checkTreeNode 12 85 14 [1,8,0,5,12,3,7,11,0,4,2] [13] [] t195344 = true := by
  decide +kernel
def t195343 : CertTree := (.branch false t205561 [(2,t205562),(6,t205563)])
theorem t195343_ok : checkTreeNode 12 85 14 [1,8,0,5,7,3,0,11,13,4,2] [] [] t195343 = true := by
  dsimp only [t195343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205561_ok,t205562_ok,t205563_ok]
  decide +kernel
def t195342 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t195342_ok : checkTreeNode 12 85 14 [1,8,0,5,7,3,13,11,0,4,2] [] [] t195342 = true := by
  decide +kernel
def t195341 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t195341_ok : checkTreeNode 12 85 14 [1,8,13,5,7,3,0,11,0,4,2] [] [] t195341 = true := by
  decide +kernel
def t195340 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195340_ok : checkTreeNode 12 85 14 [1,8,0,5,7,3,0,11,0,4,2] [13] [] t195340 = true := by
  decide +kernel
def t195339 : CertTree := (.conflictDup 0 3 8 10)
theorem t195339_ok : checkTreeNode 12 85 14 [1,9,7,5,0,3,8,0,13,4,2] [] [] t195339 = true := by
  decide +kernel
def t195338 : CertTree := (.conflictDup 1 4 6 8)
theorem t195338_ok : checkTreeNode 12 85 14 [1,9,7,5,0,3,8,13,0,4,2] [] [] t195338 = true := by
  decide +kernel
def t195337 : CertTree := (.conflictDup 1 3 4 6)
theorem t195337_ok : checkTreeNode 12 85 14 [1,9,7,5,13,3,8,0,0,4,2] [] [] t195337 = true := by
  decide +kernel
def t195336 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t195336_ok : checkTreeNode 12 85 14 [1,9,7,5,0,3,8,0,0,4,2] [13] [] t195336 = true := by
  decide +kernel
def t195335 : CertTree := (.conflictDup 4 6 8 11)
theorem t195335_ok : checkTreeNode 12 85 14 [1,7,0,5,13,3,9,11,10,4,2] [] [] t195335 = true := by
  decide +kernel
def t195334 : CertTree := (.conflictDup 1 4 7 10)
theorem t195334_ok : checkTreeNode 12 85 14 [1,7,13,5,0,3,9,11,10,4,2] [] [] t195334 = true := by
  decide +kernel
def t195333 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195333_ok : checkTreeNode 12 85 14 [1,7,0,5,0,3,9,11,10,4,2] [13] [] t195333 = true := by
  decide +kernel
def t195332 : CertTree := (.conflictDup 4 7 7 10)
theorem t195332_ok : checkTreeNode 12 85 14 [1,7,0,5,13,3,9,10,11,4,2] [] [] t195332 = true := by
  decide +kernel
def t195331 : CertTree := (.conflictDup 1 4 7 10)
theorem t195331_ok : checkTreeNode 12 85 14 [1,7,13,5,0,3,9,10,11,4,2] [] [] t195331 = true := by
  decide +kernel
def t195330 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195330_ok : checkTreeNode 12 85 14 [1,7,0,5,0,3,9,10,11,4,2] [13] [] t195330 = true := by
  decide +kernel
def t195329 : CertTree := (.branch false t205558 [(2,t205559),(8,t205560)])
theorem t195329_ok : checkTreeNode 12 85 14 [1,7,0,5,10,3,9,11,0,4,2] [] [] t195329 = true := by
  dsimp only [t195329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205558_ok,t205559_ok,t205560_ok]
  decide +kernel
def t195328 : CertTree := (.advance 3 5 t205557)
theorem t195328_ok : checkTreeNode 12 85 14 [1,7,0,5,9,3,10,11,0,4,2] [] [] t195328 = true := by
  dsimp only [t195328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205557_ok]
  decide +kernel
def t195123 : CertTree := (.branch false t205466 [(2,t205467),(4,t205468)])
theorem t195123_ok : checkTreeNode 12 85 14 [1,4,0,11,0,3,9,10,7,6,2] [] [] t195123 = true := by
  dsimp only [t195123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205466_ok,t205467_ok,t205468_ok]
  decide +kernel
def t195122 : CertTree := (.branch false t205463 [(2,t205464),(4,t205465)])
theorem t195122_ok : checkTreeNode 12 85 14 [1,4,0,10,0,3,9,11,7,6,2] [] [] t195122 = true := by
  dsimp only [t195122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205463_ok,t205464_ok,t205465_ok]
  decide +kernel
def t195121 : CertTree := (.branch false t205460 [(2,t205461),(6,t205462)])
theorem t195121_ok : checkTreeNode 12 85 14 [1,4,0,10,9,3,0,11,7,6,2] [] [] t195121 = true := by
  dsimp only [t195121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205460_ok,t205461_ok,t205462_ok]
  decide +kernel
def t174508 : CertTree := (.branch false t195350 [(4,t195351),(8,t195352)])
theorem t174508_ok : checkTreeNode 12 85 13 [1,11,9,5,0,3,7,8,0,4,2] [] [] t174508 = true := by
  dsimp only [t174508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195350_ok,t195351_ok,t195352_ok]
  decide +kernel
def t174507 : CertTree := (.branch false t195347 [(2,t195348),(4,t195349)])
theorem t174507_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,7,12,11,4,2] [] [] t174507 = true := by
  dsimp only [t174507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195347_ok,t195348_ok,t195349_ok]
  decide +kernel
def t174506 : CertTree := (.conflictDup 3 5 8 11)
theorem t174506_ok : checkTreeNode 12 85 13 [1,8,0,5,12,3,7,0,11,4,2] [] [] t174506 = true := by
  decide +kernel
def t174505 : CertTree := (.conflictDup 2 4 8 11)
theorem t174505_ok : checkTreeNode 12 85 13 [1,8,12,5,0,3,7,0,11,4,2] [] [] t174505 = true := by
  decide +kernel
def t174504 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174504_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,7,0,11,4,2] [12] [] t174504 = true := by
  decide +kernel
def t174503 : CertTree := (.conflictDup 6 8 8 11)
theorem t174503_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,7,11,12,4,2] [] [] t174503 = true := by
  decide +kernel
def t174502 : CertTree := (.branch false t195344 [(2,t195345),(8,t195346)])
theorem t174502_ok : checkTreeNode 12 85 13 [1,8,0,5,12,3,7,11,0,4,2] [] [] t174502 = true := by
  dsimp only [t174502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195344_ok,t195345_ok,t195346_ok]
  decide +kernel
def t174501 : CertTree := (.conflictDup 0 3 5 8)
theorem t174501_ok : checkTreeNode 12 85 13 [1,8,12,5,0,3,7,11,0,4,2] [] [] t174501 = true := by
  decide +kernel
def t174500 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174500_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,7,11,0,4,2] [12] [] t174500 = true := by
  decide +kernel
def t174499 : CertTree := (.conflictDup 3 5 8 10)
theorem t174499_ok : checkTreeNode 12 85 13 [1,8,0,5,11,3,7,0,12,4,2] [] [] t174499 = true := by
  decide +kernel
def t174498 : CertTree := (.conflictDup 3 6 6 8)
theorem t174498_ok : checkTreeNode 12 85 13 [1,8,0,5,11,3,7,12,0,4,2] [] [] t174498 = true := by
  decide +kernel
def t174497 : CertTree := (.conflictDup 0 3 4 7)
theorem t174497_ok : checkTreeNode 12 85 13 [1,8,12,5,11,3,7,0,0,4,2] [] [] t174497 = true := by
  decide +kernel
def t174496 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174496_ok : checkTreeNode 12 85 13 [1,8,0,5,11,3,7,0,0,4,2] [12] [] t174496 = true := by
  decide +kernel
def t174495 : CertTree := (.conflictDup 2 4 8 10)
theorem t174495_ok : checkTreeNode 12 85 13 [1,8,11,5,0,3,7,0,12,4,2] [] [] t174495 = true := by
  decide +kernel
def t174494 : CertTree := (.conflictDup 1 3 6 8)
theorem t174494_ok : checkTreeNode 12 85 13 [1,8,11,5,0,3,7,12,0,4,2] [] [] t174494 = true := by
  decide +kernel
def t174493 : CertTree := (.conflictDup 0 3 3 6)
theorem t174493_ok : checkTreeNode 12 85 13 [1,8,11,5,12,3,7,0,0,4,2] [] [] t174493 = true := by
  decide +kernel
def t174492 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174492_ok : checkTreeNode 12 85 13 [1,8,11,5,0,3,7,0,0,4,2] [12] [] t174492 = true := by
  decide +kernel
def t174491 : CertTree := (.branch false t195340 [(2,t195341),(6,t195342),(8,t195343)])
theorem t174491_ok : checkTreeNode 12 85 13 [1,8,0,5,7,3,0,11,0,4,2] [] [] t174491 = true := by
  dsimp only [t174491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195340_ok,t195341_ok,t195342_ok,t195343_ok]
  decide +kernel
def t174490 : CertTree := (.branch false t195336 [(4,t195337),(7,t195338),(8,t195339)])
theorem t174490_ok : checkTreeNode 12 85 13 [1,9,7,5,0,3,8,0,0,4,2] [] [] t174490 = true := by
  dsimp only [t174490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195336_ok,t195337_ok,t195338_ok,t195339_ok]
  decide +kernel
def t174489 : CertTree := (.conflictDup 4 6 8 11)
theorem t174489_ok : checkTreeNode 12 85 13 [1,7,0,5,12,3,11,10,9,4,2] [] [] t174489 = true := by
  decide +kernel
def t174488 : CertTree := (.conflictDup 0 4 7 11)
theorem t174488_ok : checkTreeNode 12 85 13 [1,7,12,5,0,3,11,10,9,4,2] [] [] t174488 = true := by
  decide +kernel
def t174487 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174487_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,11,10,9,4,2] [12] [] t174487 = true := by
  decide +kernel
def t174486 : CertTree := (.conflictDup 3 5 8 11)
theorem t174486_ok : checkTreeNode 12 85 13 [1,7,0,5,12,3,10,9,11,4,2] [] [] t174486 = true := by
  decide +kernel
def t174485 : CertTree := (.conflictDup 2 4 8 11)
theorem t174485_ok : checkTreeNode 12 85 13 [1,7,12,5,0,3,10,9,11,4,2] [] [] t174485 = true := by
  decide +kernel
def t174484 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174484_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,10,9,11,4,2] [12] [] t174484 = true := by
  decide +kernel
def t174483 : CertTree := (.conflictDup 3 6 8 11)
theorem t174483_ok : checkTreeNode 12 85 13 [1,7,0,5,10,3,11,9,12,4,2] [] [] t174483 = true := by
  decide +kernel
def t174482 : CertTree := (.conflictDup 0 3 6 8)
theorem t174482_ok : checkTreeNode 12 85 13 [1,7,12,5,10,3,11,9,0,4,2] [] [] t174482 = true := by
  decide +kernel
def t174481 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t174481_ok : checkTreeNode 12 85 13 [1,7,0,5,10,3,11,9,0,4,2] [12] [] t174481 = true := by
  decide +kernel
def t174480 : CertTree := (.branch false t195333 [(2,t195334),(4,t195335)])
theorem t174480_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,9,11,10,4,2] [] [] t174480 = true := by
  dsimp only [t174480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195333_ok,t195334_ok,t195335_ok]
  decide +kernel
def t174479 : CertTree := (.branch false t195330 [(2,t195331),(4,t195332)])
theorem t174479_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,9,10,11,4,2] [] [] t174479 = true := by
  dsimp only [t174479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195330_ok,t195331_ok,t195332_ok]
  decide +kernel
def t174478 : CertTree := (.advance 4 6 t195329)
theorem t174478_ok : checkTreeNode 12 85 13 [1,7,0,5,10,3,9,11,0,4,2] [] [] t174478 = true := by
  dsimp only [t174478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195329_ok]
  decide +kernel
def t174477 : CertTree := (.advance 5 7 t195328)
theorem t174477_ok : checkTreeNode 12 85 13 [1,7,0,5,9,3,10,11,0,4,2] [] [] t174477 = true := by
  dsimp only [t174477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195328_ok]
  decide +kernel
def t173981 : CertTree := (.conflictDup 4 6 8 11)
theorem t173981_ok : checkTreeNode 12 85 13 [1,4,0,10,12,3,11,9,7,6,2] [] [] t173981 = true := by
  decide +kernel
def t173980 : CertTree := (.conflictDup 2 4 7 10)
theorem t173980_ok : checkTreeNode 12 85 13 [1,4,12,10,0,3,11,9,7,6,2] [] [] t173980 = true := by
  decide +kernel
def t173979 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173979_ok : checkTreeNode 12 85 13 [1,4,0,10,0,3,11,9,7,6,2] [12] [] t173979 = true := by
  decide +kernel
def t173978 : CertTree := (.advance 8 10 t195123)
theorem t173978_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,9,10,7,6,2] [] [] t173978 = true := by
  dsimp only [t173978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195123_ok]
  decide +kernel
def t173977 : CertTree := (.advance 8 10 t195122)
theorem t173977_ok : checkTreeNode 12 85 13 [1,4,0,10,0,3,9,11,7,6,2] [] [] t173977 = true := by
  dsimp only [t173977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195122_ok]
  decide +kernel
def t173976 : CertTree := (.advance 8 10 t195121)
theorem t173976_ok : checkTreeNode 12 85 13 [1,4,0,10,9,3,0,11,7,6,2] [] [] t173976 = true := by
  dsimp only [t173976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195121_ok]
  decide +kernel
def t173975 : CertTree := (.conflictDup 4 6 8 11)
theorem t173975_ok : checkTreeNode 12 85 13 [1,4,0,9,12,3,11,10,7,6,2] [] [] t173975 = true := by
  decide +kernel
def t173974 : CertTree := (.conflictDup 1 4 7 11)
theorem t173974_ok : checkTreeNode 12 85 13 [1,4,12,9,0,3,11,10,7,6,2] [] [] t173974 = true := by
  decide +kernel
def t173973 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173973_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,11,10,7,6,2] [12] [] t173973 = true := by
  decide +kernel
def t140753 : CertTree := (.conflictDup 6 8 8 10)
theorem t140753_ok : checkTreeNode 12 85 12 [1,0,9,5,0,3,7,8,11,4,2] [] [] t140753 = true := by
  decide +kernel
def t140752 : CertTree := (.conflictDup 2 4 4 6)
theorem t140752_ok : checkTreeNode 12 85 12 [1,0,9,5,11,3,7,8,0,4,2] [] [] t140752 = true := by
  decide +kernel
def t140751 : CertTree := (.advance 0 2 t174508)
theorem t140751_ok : checkTreeNode 12 85 12 [1,11,9,5,0,3,7,8,0,4,2] [] [] t140751 = true := by
  dsimp only [t140751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174508_ok]
  decide +kernel
def t140750 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140750_ok : checkTreeNode 12 85 12 [1,0,9,5,0,3,7,8,0,4,2] [11] [] t140750 = true := by
  decide +kernel
def t140749 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082)] [])
theorem t140749_ok : checkTreeNode 12 85 12 [1,0,8,5,0,3,7,9,11,4,2] [] [] t140749 = true := by
  decide +kernel
def t140748 : CertTree := (.conflictDup 3 5 6 8)
theorem t140748_ok : checkTreeNode 12 85 12 [1,0,8,5,11,3,7,9,0,4,2] [] [] t140748 = true := by
  decide +kernel
def t140747 : CertTree := (.conflictDup 1 3 5 8)
theorem t140747_ok : checkTreeNode 12 85 12 [1,11,8,5,0,3,7,9,0,4,2] [] [] t140747 = true := by
  decide +kernel
def t140746 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140746_ok : checkTreeNode 12 85 12 [1,0,8,5,0,3,7,9,0,4,2] [11] [] t140746 = true := by
  decide +kernel
def t140745 : CertTree := (.branch false t174504 [(2,t174505),(4,t174506),(7,t174507)])
theorem t140745_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,7,0,11,4,2] [] [] t140745 = true := by
  dsimp only [t140745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174504_ok,t174505_ok,t174506_ok,t174507_ok]
  decide +kernel
def t140744 : CertTree := (.branch false t174500 [(2,t174501),(4,t174502),(8,t174503)])
theorem t140744_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,7,11,0,4,2] [] [] t140744 = true := by
  dsimp only [t140744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174500_ok,t174501_ok,t174502_ok,t174503_ok]
  decide +kernel
def t140743 : CertTree := (.branch false t174496 [(2,t174497),(7,t174498),(8,t174499)])
theorem t140743_ok : checkTreeNode 12 85 12 [1,8,0,5,11,3,7,0,0,4,2] [] [] t140743 = true := by
  dsimp only [t140743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174496_ok,t174497_ok,t174498_ok,t174499_ok]
  decide +kernel
def t140742 : CertTree := (.branch false t174492 [(4,t174493),(7,t174494),(8,t174495)])
theorem t140742_ok : checkTreeNode 12 85 12 [1,8,11,5,0,3,7,0,0,4,2] [] [] t140742 = true := by
  dsimp only [t140742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174492_ok,t174493_ok,t174494_ok,t174495_ok]
  decide +kernel
def t140741 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140741_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,7,0,0,4,2] [11] [] t140741 = true := by
  decide +kernel
def t140740 : CertTree := (.conflictDup 3 6 8 10)
theorem t140740_ok : checkTreeNode 12 85 12 [1,8,0,5,7,3,0,0,11,4,2] [] [] t140740 = true := by
  decide +kernel
def t140739 : CertTree := (.advance 3 5 t174491)
theorem t140739_ok : checkTreeNode 12 85 12 [1,8,0,5,7,3,0,11,0,4,2] [] [] t140739 = true := by
  dsimp only [t140739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174491_ok]
  decide +kernel
def t140738 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t140738_ok : checkTreeNode 12 85 12 [1,8,0,5,7,3,11,0,0,4,2] [] [] t140738 = true := by
  decide +kernel
def t140737 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t140737_ok : checkTreeNode 12 85 12 [1,8,11,5,7,3,0,0,0,4,2] [] [] t140737 = true := by
  decide +kernel
def t140736 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t140736_ok : checkTreeNode 12 85 12 [1,8,0,5,7,3,0,0,0,4,2] [11] [] t140736 = true := by
  decide +kernel
def t140735 : CertTree := (.conflictDup 0 3 8 11)
theorem t140735_ok : checkTreeNode 12 85 12 [1,9,7,5,0,3,0,8,11,4,2] [] [] t140735 = true := by
  decide +kernel
def t140734 : CertTree := (.conflictDup 0 4 5 8)
theorem t140734_ok : checkTreeNode 12 85 12 [1,9,7,5,0,3,11,8,0,4,2] [] [] t140734 = true := by
  decide +kernel
def t140733 : CertTree := (.conflictDup 1 3 3 5)
theorem t140733_ok : checkTreeNode 12 85 12 [1,9,7,5,11,3,0,8,0,4,2] [] [] t140733 = true := by
  decide +kernel
def t140732 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140732_ok : checkTreeNode 12 85 12 [1,9,7,5,0,3,0,8,0,4,2] [11] [] t140732 = true := by
  decide +kernel
def t140731 : CertTree := (.advance 2 4 t174490)
theorem t140731_ok : checkTreeNode 12 85 12 [1,9,7,5,0,3,8,0,0,4,2] [] [] t140731 = true := by
  dsimp only [t140731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174490_ok]
  decide +kernel
def t140730 : CertTree := (.branch false t174487 [(2,t174488),(4,t174489)])
theorem t140730_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,11,10,9,4,2] [] [] t140730 = true := by
  dsimp only [t140730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174487_ok,t174488_ok,t174489_ok]
  decide +kernel
def t140729 : CertTree := (.conflictDup 3 6 7 9)
theorem t140729_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,0,10,9,4,2] [] [] t140729 = true := by
  decide +kernel
def t140728 : CertTree := (.conflictDup 1 4 7 10)
theorem t140728_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,0,10,9,4,2] [] [] t140728 = true := by
  decide +kernel
def t140727 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140727_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,0,10,9,4,2] [11] [] t140727 = true := by
  decide +kernel
def t140726 : CertTree := (.conflictDup 5 7 8 10)
theorem t140726_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,11,9,10,4,2] [] [] t140726 = true := by
  decide +kernel
def t140725 : CertTree := (.conflictDup 3 5 8 11)
theorem t140725_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,0,9,10,4,2] [] [] t140725 = true := by
  decide +kernel
def t140724 : CertTree := (.conflictDup 2 4 8 11)
theorem t140724_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,0,9,10,4,2] [] [] t140724 = true := by
  decide +kernel
def t140723 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140723_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,0,9,10,4,2] [11] [] t140723 = true := by
  decide +kernel
def t140722 : CertTree := (.branch false t174484 [(2,t174485),(4,t174486)])
theorem t140722_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,10,9,11,4,2] [] [] t140722 = true := by
  dsimp only [t140722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174484_ok,t174485_ok,t174486_ok]
  decide +kernel
def t140721 : CertTree := (.conflictDup 3 6 6 8)
theorem t140721_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,10,9,0,4,2] [] [] t140721 = true := by
  decide +kernel
def t140720 : CertTree := (.conflictDup 0 3 6 8)
theorem t140720_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,10,9,0,4,2] [] [] t140720 = true := by
  decide +kernel
def t140719 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140719_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,10,9,0,4,2] [11] [] t140719 = true := by
  decide +kernel
def t140718 : CertTree := (.conflictDup 3 5 8 10)
theorem t140718_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,0,9,11,4,2] [] [] t140718 = true := by
  decide +kernel
def t140717 : CertTree := (.branch false t174481 [(2,t174482),(8,t174483)])
theorem t140717_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,11,9,0,4,2] [] [] t140717 = true := by
  dsimp only [t140717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174481_ok,t174482_ok,t174483_ok]
  decide +kernel
def t140716 : CertTree := (.conflictDup 1 3 3 6)
theorem t140716_ok : checkTreeNode 12 85 12 [1,7,11,5,10,3,0,9,0,4,2] [] [] t140716 = true := by
  decide +kernel
def t140715 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140715_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,0,9,0,4,2] [11] [] t140715 = true := by
  decide +kernel
def t140714 : CertTree := (.conflictDup 1 3 8 11)
theorem t140714_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,0,9,11,4,2] [] [] t140714 = true := by
  decide +kernel
def t140713 : CertTree := (.conflictDup 0 4 5 8)
theorem t140713_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,11,9,0,4,2] [] [] t140713 = true := by
  decide +kernel
def t140712 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t140712_ok : checkTreeNode 12 85 12 [1,7,10,5,11,3,0,9,0,4,2] [] [] t140712 = true := by
  decide +kernel
def t140711 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140711_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,0,9,0,4,2] [11] [] t140711 = true := by
  decide +kernel
def t140710 : CertTree := (.advance 5 7 t174480)
theorem t140710_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,9,11,10,4,2] [] [] t140710 = true := by
  dsimp only [t140710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174480_ok]
  decide +kernel
def t140709 : CertTree := (.conflictDup 3 5 8 11)
theorem t140709_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,9,0,10,4,2] [] [] t140709 = true := by
  decide +kernel
def t140708 : CertTree := (.conflictDup 2 4 8 11)
theorem t140708_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,9,0,10,4,2] [] [] t140708 = true := by
  decide +kernel
def t140707 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140707_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,9,0,10,4,2] [11] [] t140707 = true := by
  decide +kernel
def t140706 : CertTree := (.advance 5 7 t174479)
theorem t140706_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,9,10,11,4,2] [] [] t140706 = true := by
  dsimp only [t140706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174479_ok]
  decide +kernel
def t140705 : CertTree := (.conflictDup 3 6 6 8)
theorem t140705_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,9,10,0,4,2] [] [] t140705 = true := by
  decide +kernel
def t140704 : CertTree := (.conflictDup 0 3 6 8)
theorem t140704_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,9,10,0,4,2] [] [] t140704 = true := by
  decide +kernel
def t140703 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140703_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,9,10,0,4,2] [11] [] t140703 = true := by
  decide +kernel
def t140702 : CertTree := (.conflictDup 3 5 8 10)
theorem t140702_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,9,0,11,4,2] [] [] t140702 = true := by
  decide +kernel
def t140701 : CertTree := (.advance 5 7 t174478)
theorem t140701_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,9,11,0,4,2] [] [] t140701 = true := by
  dsimp only [t140701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174478_ok]
  decide +kernel
def t140700 : CertTree := (.conflictDup 1 3 3 6)
theorem t140700_ok : checkTreeNode 12 85 12 [1,7,11,5,10,3,9,0,0,4,2] [] [] t140700 = true := by
  decide +kernel
def t140699 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t140699_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,9,0,0,4,2] [11] [] t140699 = true := by
  decide +kernel
def t140698 : CertTree := (.conflictDup 1 3 8 11)
theorem t140698_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,9,0,11,4,2] [] [] t140698 = true := by
  decide +kernel
def t140697 : CertTree := (.conflictDup 0 4 5 8)
theorem t140697_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,9,11,0,4,2] [] [] t140697 = true := by
  decide +kernel
def t140696 : CertTree := (.conflictDup 0 4 4 7)
theorem t140696_ok : checkTreeNode 12 85 12 [1,7,10,5,11,3,9,0,0,4,2] [] [] t140696 = true := by
  decide +kernel
def t140695 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t140695_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,9,0,0,4,2] [11] [] t140695 = true := by
  decide +kernel
def t140694 : CertTree := (.conflictDup 3 6 8 11)
theorem t140694_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,0,10,11,4,2] [] [] t140694 = true := by
  decide +kernel
def t140693 : CertTree := (.conflictDup 3 5 5 7)
theorem t140693_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,11,10,0,4,2] [] [] t140693 = true := by
  decide +kernel
def t140692 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t140692_ok : checkTreeNode 12 85 12 [1,7,11,5,9,3,0,10,0,4,2] [] [] t140692 = true := by
  decide +kernel
def t140691 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140691_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,0,10,0,4,2] [11] [] t140691 = true := by
  decide +kernel
def t140690 : CertTree := (.conflictDup 3 6 8 11)
theorem t140690_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,10,0,11,4,2] [] [] t140690 = true := by
  decide +kernel
def t140689 : CertTree := (.advance 4 6 t174477)
theorem t140689_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,10,11,0,4,2] [] [] t140689 = true := by
  dsimp only [t140689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174477_ok]
  decide +kernel
def t140688 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t140688_ok : checkTreeNode 12 85 12 [1,7,11,5,9,3,10,0,0,4,2] [] [] t140688 = true := by
  decide +kernel
def t140687 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t140687_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,10,0,0,4,2] [11] [] t140687 = true := by
  decide +kernel
def t140686 : CertTree := (.conflictDup 0 3 8 11)
theorem t140686_ok : checkTreeNode 12 85 12 [1,7,9,5,0,3,0,10,11,4,2] [] [] t140686 = true := by
  decide +kernel
def t140685 : CertTree := (.conflictDup 1 4 6 8)
theorem t140685_ok : checkTreeNode 12 85 12 [1,7,9,5,0,3,11,10,0,4,2] [] [] t140685 = true := by
  decide +kernel
def t140684 : CertTree := (.conflictDup 2 4 4 6)
theorem t140684_ok : checkTreeNode 12 85 12 [1,7,9,5,11,3,0,10,0,4,2] [] [] t140684 = true := by
  decide +kernel
def t140683 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140683_ok : checkTreeNode 12 85 12 [1,7,9,5,0,3,0,10,0,4,2] [11] [] t140683 = true := by
  decide +kernel
def t140682 : CertTree := (.conflictDup 0 3 8 11)
theorem t140682_ok : checkTreeNode 12 85 12 [1,7,9,5,0,3,10,0,11,4,2] [] [] t140682 = true := by
  decide +kernel
def t140681 : CertTree := (.conflictDup 1 4 6 8)
theorem t140681_ok : checkTreeNode 12 85 12 [1,7,9,5,0,3,10,11,0,4,2] [] [] t140681 = true := by
  decide +kernel
def t140680 : CertTree := (.conflictDup 2 4 4 6)
theorem t140680_ok : checkTreeNode 12 85 12 [1,7,9,5,11,3,10,0,0,4,2] [] [] t140680 = true := by
  decide +kernel
def t140679 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t140679_ok : checkTreeNode 12 85 12 [1,7,9,5,0,3,10,0,0,4,2] [11] [] t140679 = true := by
  decide +kernel
def t139929 : CertTree := (.branch false t173979 [(2,t173980),(4,t173981)])
theorem t139929_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,11,9,7,6,2] [] [] t139929 = true := by
  dsimp only [t139929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173979_ok,t173980_ok,t173981_ok]
  decide +kernel
def t139928 : CertTree := (.conflictDup 3 6 7 11)
theorem t139928_ok : checkTreeNode 12 85 12 [1,4,0,10,11,3,0,9,7,6,2] [] [] t139928 = true := by
  decide +kernel
def t139927 : CertTree := (.conflictDup 1 3 8 11)
theorem t139927_ok : checkTreeNode 12 85 12 [1,4,11,10,0,3,0,9,7,6,2] [] [] t139927 = true := by
  decide +kernel
def t139926 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139926_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,0,9,7,6,2] [11] [] t139926 = true := by
  decide +kernel
def t139925 : CertTree := (.conflictDup 4 7 7 10)
theorem t139925_ok : checkTreeNode 12 85 12 [1,4,0,0,11,3,9,10,7,6,2] [] [] t139925 = true := by
  decide +kernel
def t139924 : CertTree := (.advance 5 7 t173978)
theorem t139924_ok : checkTreeNode 12 85 12 [1,4,0,11,0,3,9,10,7,6,2] [] [] t139924 = true := by
  dsimp only [t139924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173978_ok]
  decide +kernel
def t139923 : CertTree := (.conflictDup 1 3 8 11)
theorem t139923_ok : checkTreeNode 12 85 12 [1,4,11,0,0,3,9,10,7,6,2] [] [] t139923 = true := by
  decide +kernel
def t139922 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t139922_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,9,10,7,6,2] [11] [] t139922 = true := by
  decide +kernel
def t139921 : CertTree := (.advance 5 7 t173977)
theorem t139921_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,9,11,7,6,2] [] [] t139921 = true := by
  dsimp only [t139921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173977_ok]
  decide +kernel
def t139920 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t139920_ok : checkTreeNode 12 85 12 [1,4,0,10,11,3,9,0,7,6,2] [] [] t139920 = true := by
  decide +kernel
def t139919 : CertTree := (.conflictDup 1 3 8 11)
theorem t139919_ok : checkTreeNode 12 85 12 [1,4,11,10,0,3,9,0,7,6,2] [] [] t139919 = true := by
  decide +kernel
def t139918 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139918_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,9,0,7,6,2] [11] [] t139918 = true := by
  decide +kernel
def t139917 : CertTree := (.conflictDup 4 7 7 10)
theorem t139917_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,11,10,7,6,2] [] [] t139917 = true := by
  decide +kernel
def t139916 : CertTree := (.conflictDup 3 6 7 10)
theorem t139916_ok : checkTreeNode 12 85 12 [1,4,0,11,9,3,0,10,7,6,2] [] [] t139916 = true := by
  decide +kernel
def t139915 : CertTree := (.conflictDup 1 3 8 11)
theorem t139915_ok : checkTreeNode 12 85 12 [1,4,11,0,9,3,0,10,7,6,2] [] [] t139915 = true := by
  decide +kernel
def t139914 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139914_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,0,10,7,6,2] [11] [] t139914 = true := by
  decide +kernel
def t139913 : CertTree := (.advance 4 6 t173976)
theorem t139913_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,0,11,7,6,2] [] [] t139913 = true := by
  dsimp only [t139913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173976_ok]
  decide +kernel
def t139912 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t139912_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,11,0,7,6,2] [] [] t139912 = true := by
  decide +kernel
def t139911 : CertTree := (.conflictDup 1 3 8 11)
theorem t139911_ok : checkTreeNode 12 85 12 [1,4,11,10,9,3,0,0,7,6,2] [] [] t139911 = true := by
  decide +kernel
def t139910 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t139910_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,0,0,7,6,2] [11] [] t139910 = true := by
  decide +kernel
def t139909 : CertTree := (.branch false t173973 [(2,t173974),(4,t173975)])
theorem t139909_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,11,10,7,6,2] [] [] t139909 = true := by
  dsimp only [t139909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173973_ok,t173974_ok,t173975_ok]
  decide +kernel
def t139908 : CertTree := (.conflictDup 3 6 7 10)
theorem t139908_ok : checkTreeNode 12 85 12 [1,4,0,9,11,3,0,10,7,6,2] [] [] t139908 = true := by
  decide +kernel
def t139907 : CertTree := (.conflictDup 1 3 8 11)
theorem t139907_ok : checkTreeNode 12 85 12 [1,4,11,9,0,3,0,10,7,6,2] [] [] t139907 = true := by
  decide +kernel
def t139906 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139906_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,0,10,7,6,2] [11] [] t139906 = true := by
  decide +kernel
def t101872 : CertTree := (.branch false t140750 [(1,t140751),(4,t140752),(8,t140753)])
theorem t101872_ok : checkTreeNode 12 85 11 [1,0,9,5,0,3,7,8,0,4,2] [] [] t101872 = true := by
  dsimp only [t101872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140750_ok,t140751_ok,t140752_ok,t140753_ok]
  decide +kernel
def t101871 : CertTree := (.branch false t140746 [(1,t140747),(4,t140748),(8,t140749)])
theorem t101871_ok : checkTreeNode 12 85 11 [1,0,8,5,0,3,7,9,0,4,2] [] [] t101871 = true := by
  dsimp only [t101871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140746_ok,t140747_ok,t140748_ok,t140749_ok]
  decide +kernel
def t101870 : CertTree := (.branch false t140741 [(2,t140742),(4,t140743),(7,t140744),(8,t140745)])
theorem t101870_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,7,0,0,4,2] [] [] t101870 = true := by
  dsimp only [t101870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140741_ok,t140742_ok,t140743_ok,t140744_ok,t140745_ok]
  decide +kernel
def t101869 : CertTree := (.branch false t140736 [(2,t140737),(6,t140738),(7,t140739),(8,t140740)])
theorem t101869_ok : checkTreeNode 12 85 11 [1,8,0,5,7,3,0,0,0,4,2] [] [] t101869 = true := by
  dsimp only [t101869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140736_ok,t140737_ok,t140738_ok,t140739_ok,t140740_ok]
  decide +kernel
def t101868 : CertTree := (.branch false t140732 [(4,t140733),(6,t140734),(8,t140735)])
theorem t101868_ok : checkTreeNode 12 85 11 [1,9,7,5,0,3,0,8,0,4,2] [] [] t101868 = true := by
  dsimp only [t101868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140732_ok,t140733_ok,t140734_ok,t140735_ok]
  decide +kernel
def t101867 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101867_ok : checkTreeNode 12 85 11 [1,0,7,5,0,3,8,10,9,4,2] [] [] t101867 = true := by
  decide +kernel
def t101866 : CertTree := (.conflictDup 3 5 8 11)
theorem t101866_ok : checkTreeNode 12 85 11 [1,0,7,5,10,3,8,0,9,4,2] [] [] t101866 = true := by
  decide +kernel
def t101865 : CertTree := (.conflictDup 0 2 5 7)
theorem t101865_ok : checkTreeNode 12 85 11 [1,10,7,5,0,3,8,0,9,4,2] [] [] t101865 = true := by
  decide +kernel
def t101864 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101864_ok : checkTreeNode 12 85 11 [1,0,7,5,0,3,8,0,9,4,2] [10] [] t101864 = true := by
  decide +kernel
def t101863 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101863_ok : checkTreeNode 12 85 11 [1,0,7,5,0,3,8,9,10,4,2] [] [] t101863 = true := by
  decide +kernel
def t101862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t101862_ok : checkTreeNode 12 85 11 [1,0,7,5,10,3,8,9,0,4,2] [] [] t101862 = true := by
  decide +kernel
def t101861 : CertTree := (.conflictDup 1 3 6 8)
theorem t101861_ok : checkTreeNode 12 85 11 [1,10,7,5,0,3,8,9,0,4,2] [] [] t101861 = true := by
  decide +kernel
def t101860 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101860_ok : checkTreeNode 12 85 11 [1,0,7,5,0,3,8,9,0,4,2] [10] [] t101860 = true := by
  decide +kernel
def t101859 : CertTree := (.advance 5 7 t140731)
theorem t101859_ok : checkTreeNode 12 85 11 [1,9,7,5,0,3,8,0,0,4,2] [] [] t101859 = true := by
  dsimp only [t101859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140731_ok]
  decide +kernel
def t101858 : CertTree := (.branch false t140727 [(2,t140728),(4,t140729),(6,t140730)])
theorem t101858_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,0,10,9,4,2] [] [] t101858 = true := by
  dsimp only [t101858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140727_ok,t140728_ok,t140729_ok,t140730_ok]
  decide +kernel
def t101857 : CertTree := (.conflictDup 5 7 8 10)
theorem t101857_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,10,0,9,4,2] [] [] t101857 = true := by
  decide +kernel
def t101856 : CertTree := (.conflictDup 3 5 8 11)
theorem t101856_ok : checkTreeNode 12 85 11 [1,7,0,5,10,3,0,0,9,4,2] [] [] t101856 = true := by
  decide +kernel
def t101855 : CertTree := (.conflictDup 2 4 8 11)
theorem t101855_ok : checkTreeNode 12 85 11 [1,7,10,5,0,3,0,0,9,4,2] [] [] t101855 = true := by
  decide +kernel
def t101854 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t101854_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,0,0,9,4,2] [10] [] t101854 = true := by
  decide +kernel
def t101853 : CertTree := (.branch false t140723 [(2,t140724),(4,t140725),(6,t140726)])
theorem t101853_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,0,9,10,4,2] [] [] t101853 = true := by
  dsimp only [t101853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140723_ok,t140724_ok,t140725_ok,t140726_ok]
  decide +kernel
def t101852 : CertTree := (.branch false t140719 [(2,t140720),(4,t140721),(8,t140722)])
theorem t101852_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,10,9,0,4,2] [] [] t101852 = true := by
  dsimp only [t101852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140719_ok,t140720_ok,t140721_ok,t140722_ok]
  decide +kernel
def t101851 : CertTree := (.branch false t140715 [(2,t140716),(6,t140717),(8,t140718)])
theorem t101851_ok : checkTreeNode 12 85 11 [1,7,0,5,10,3,0,9,0,4,2] [] [] t101851 = true := by
  dsimp only [t101851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140715_ok,t140716_ok,t140717_ok,t140718_ok]
  decide +kernel
def t101850 : CertTree := (.branch false t140711 [(4,t140712),(6,t140713),(8,t140714)])
theorem t101850_ok : checkTreeNode 12 85 11 [1,7,10,5,0,3,0,9,0,4,2] [] [] t101850 = true := by
  dsimp only [t101850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140711_ok,t140712_ok,t140713_ok,t140714_ok]
  decide +kernel
def t101849 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101849_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,0,9,0,4,2] [10] [] t101849 = true := by
  decide +kernel
def t101848 : CertTree := (.branch false t140707 [(2,t140708),(4,t140709),(7,t140710)])
theorem t101848_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,9,0,10,4,2] [] [] t101848 = true := by
  dsimp only [t101848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140707_ok,t140708_ok,t140709_ok,t140710_ok]
  decide +kernel
def t101847 : CertTree := (.branch false t140703 [(2,t140704),(4,t140705),(8,t140706)])
theorem t101847_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,9,10,0,4,2] [] [] t101847 = true := by
  dsimp only [t101847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140703_ok,t140704_ok,t140705_ok,t140706_ok]
  decide +kernel
def t101846 : CertTree := (.branch false t140699 [(2,t140700),(7,t140701),(8,t140702)])
theorem t101846_ok : checkTreeNode 12 85 11 [1,7,0,5,10,3,9,0,0,4,2] [] [] t101846 = true := by
  dsimp only [t101846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140699_ok,t140700_ok,t140701_ok,t140702_ok]
  decide +kernel
def t101845 : CertTree := (.branch false t140695 [(4,t140696),(7,t140697),(8,t140698)])
theorem t101845_ok : checkTreeNode 12 85 11 [1,7,10,5,0,3,9,0,0,4,2] [] [] t101845 = true := by
  dsimp only [t101845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140695_ok,t140696_ok,t140697_ok,t140698_ok]
  decide +kernel
def t101844 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t101844_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,9,0,0,4,2] [10] [] t101844 = true := by
  decide +kernel
def t101843 : CertTree := (.conflictDup 3 5 8 10)
theorem t101843_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,0,0,10,4,2] [] [] t101843 = true := by
  decide +kernel
def t101842 : CertTree := (.branch false t140691 [(2,t140692),(6,t140693),(8,t140694)])
theorem t101842_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,0,10,0,4,2] [] [] t101842 = true := by
  dsimp only [t101842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140691_ok,t140692_ok,t140693_ok,t140694_ok]
  decide +kernel
def t101841 : CertTree := (.branch false t140687 [(2,t140688),(7,t140689),(8,t140690)])
theorem t101841_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,10,0,0,4,2] [] [] t101841 = true := by
  dsimp only [t101841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140687_ok,t140688_ok,t140689_ok,t140690_ok]
  decide +kernel
def t101840 : CertTree := (.conflictDup 1 3 3 6)
theorem t101840_ok : checkTreeNode 12 85 11 [1,7,10,5,9,3,0,0,0,4,2] [] [] t101840 = true := by
  decide +kernel
def t101839 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t101839_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,0,0,0,4,2] [10] [] t101839 = true := by
  decide +kernel
def t101838 : CertTree := (.conflictDup 1 3 8 11)
theorem t101838_ok : checkTreeNode 12 85 11 [1,7,9,5,0,3,0,0,10,4,2] [] [] t101838 = true := by
  decide +kernel
def t101837 : CertTree := (.branch false t140683 [(4,t140684),(6,t140685),(8,t140686)])
theorem t101837_ok : checkTreeNode 12 85 11 [1,7,9,5,0,3,0,10,0,4,2] [] [] t101837 = true := by
  dsimp only [t101837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140683_ok,t140684_ok,t140685_ok,t140686_ok]
  decide +kernel
def t101836 : CertTree := (.branch false t140679 [(4,t140680),(7,t140681),(8,t140682)])
theorem t101836_ok : checkTreeNode 12 85 11 [1,7,9,5,0,3,10,0,0,4,2] [] [] t101836 = true := by
  dsimp only [t101836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140679_ok,t140680_ok,t140681_ok,t140682_ok]
  decide +kernel
def t101835 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t101835_ok : checkTreeNode 12 85 11 [1,7,9,5,10,3,0,0,0,4,2] [] [] t101835 = true := by
  decide +kernel
def t101834 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t101834_ok : checkTreeNode 12 85 11 [1,7,9,5,0,3,0,0,0,4,2] [10] [] t101834 = true := by
  decide +kernel
def t101069 : CertTree := (.conflictDup 5 7 8 10)
theorem t101069_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,10,9,7,6,2] [] [] t101069 = true := by
  decide +kernel
def t101068 : CertTree := (.conflictDup 4 6 8 10)
theorem t101068_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,0,9,7,6,2] [] [] t101068 = true := by
  decide +kernel
def t101067 : CertTree := (.branch false t139926 [(2,t139927),(4,t139928),(6,t139929)])
theorem t101067_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,0,9,7,6,2] [] [] t101067 = true := by
  dsimp only [t101067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139926_ok,t139927_ok,t139928_ok,t139929_ok]
  decide +kernel
def t101066 : CertTree := (.conflictDup 0 3 8 11)
theorem t101066_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,0,9,7,6,2] [] [] t101066 = true := by
  decide +kernel
def t101065 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t101065_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,0,9,7,6,2] [10] [] t101065 = true := by
  decide +kernel
def t101064 : CertTree := (.branch false t139922 [(2,t139923),(3,t139924),(4,t139925)])
theorem t101064_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,9,10,7,6,2] [] [] t101064 = true := by
  dsimp only [t101064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139922_ok,t139923_ok,t139924_ok,t139925_ok]
  decide +kernel
def t101063 : CertTree := (.conflictDup 4 6 8 10)
theorem t101063_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,9,0,7,6,2] [] [] t101063 = true := by
  decide +kernel
def t101062 : CertTree := (.branch false t139918 [(2,t139919),(4,t139920),(7,t139921)])
theorem t101062_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,9,0,7,6,2] [] [] t101062 = true := by
  dsimp only [t101062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139918_ok,t139919_ok,t139920_ok,t139921_ok]
  decide +kernel
def t101061 : CertTree := (.conflictDup 0 3 8 11)
theorem t101061_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,9,0,7,6,2] [] [] t101061 = true := by
  decide +kernel
def t101060 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t101060_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,9,0,7,6,2] [10] [] t101060 = true := by
  decide +kernel
def t101059 : CertTree := (.branch false t139914 [(2,t139915),(3,t139916),(6,t139917)])
theorem t101059_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,0,10,7,6,2] [] [] t101059 = true := by
  dsimp only [t101059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139914_ok,t139915_ok,t139916_ok,t139917_ok]
  decide +kernel
def t101058 : CertTree := (.conflictDup 5 7 8 10)
theorem t101058_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,10,0,7,6,2] [] [] t101058 = true := by
  decide +kernel
def t101057 : CertTree := (.branch false t139910 [(2,t139911),(6,t139912),(7,t139913)])
theorem t101057_ok : checkTreeNode 12 85 11 [1,4,0,10,9,3,0,0,7,6,2] [] [] t101057 = true := by
  dsimp only [t101057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139910_ok,t139911_ok,t139912_ok,t139913_ok]
  decide +kernel
def t101056 : CertTree := (.conflictDup 0 3 8 11)
theorem t101056_ok : checkTreeNode 12 85 11 [1,4,10,0,9,3,0,0,7,6,2] [] [] t101056 = true := by
  decide +kernel
def t101055 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t101055_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,0,0,7,6,2] [10] [] t101055 = true := by
  decide +kernel
def t101054 : CertTree := (.branch false t139906 [(2,t139907),(4,t139908),(6,t139909)])
theorem t101054_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,0,10,7,6,2] [] [] t101054 = true := by
  dsimp only [t101054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139906_ok,t139907_ok,t139908_ok,t139909_ok]
  decide +kernel
def t101053 : CertTree := (.conflictDup 5 7 8 10)
theorem t101053_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,10,0,7,6,2] [] [] t101053 = true := by
  decide +kernel
def t101052 : CertTree := (.conflictDup 4 6 8 10)
theorem t101052_ok : checkTreeNode 12 85 11 [1,4,0,9,10,3,0,0,7,6,2] [] [] t101052 = true := by
  decide +kernel
def t101051 : CertTree := (.conflictDup 0 3 8 11)
theorem t101051_ok : checkTreeNode 12 85 11 [1,4,10,9,0,3,0,0,7,6,2] [] [] t101051 = true := by
  decide +kernel
def t101050 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t101050_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,0,0,7,6,2] [10] [] t101050 = true := by
  decide +kernel
def t63912 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t63912_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,7,9,8,4,2] [] [] t63912 = true := by
  decide +kernel
def t63911 : CertTree := (.conflictDup 3 5 8 11)
theorem t63911_ok : checkTreeNode 12 85 10 [1,0,0,5,9,3,7,0,8,4,2] [] [] t63911 = true := by
  decide +kernel
def t63910 : CertTree := (.conflictDup 2 4 8 11)
theorem t63910_ok : checkTreeNode 12 85 10 [1,0,9,5,0,3,7,0,8,4,2] [] [] t63910 = true := by
  decide +kernel
def t63909 : CertTree := (.conflictDup 0 2 5 7)
theorem t63909_ok : checkTreeNode 12 85 10 [1,9,0,5,0,3,7,0,8,4,2] [] [] t63909 = true := by
  decide +kernel
def t63908 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t63908_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,7,0,8,4,2] [9] [] t63908 = true := by
  decide +kernel
def t63907 : CertTree := (.conflictDup 6 8 8 11)
theorem t63907_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,7,8,9,4,2] [] [] t63907 = true := by
  decide +kernel
def t63906 : CertTree := (.dual 9999 [(597,p 0x2e5a502d2716930b49489a3082),(149,p 0xb96940949c38e1882),(1194,p 0x38a1082)] [])
theorem t63906_ok : checkTreeNode 12 85 10 [1,0,0,5,9,3,7,8,0,4,2] [] [] t63906 = true := by
  decide +kernel
def t63905 : CertTree := (.advance 5 7 t101872)
theorem t63905_ok : checkTreeNode 12 85 10 [1,0,9,5,0,3,7,8,0,4,2] [] [] t63905 = true := by
  dsimp only [t63905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101872_ok]
  decide +kernel
def t63904 : CertTree := (.conflictDup 0 2 5 7)
theorem t63904_ok : checkTreeNode 12 85 10 [1,9,0,5,0,3,7,8,0,4,2] [] [] t63904 = true := by
  decide +kernel
def t63903 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t63903_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,7,8,0,4,2] [9] [] t63903 = true := by
  decide +kernel
def t63902 : CertTree := (.conflictDup 2 4 8 10)
theorem t63902_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,7,0,9,4,2] [] [] t63902 = true := by
  decide +kernel
def t63901 : CertTree := (.advance 5 7 t101871)
theorem t63901_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,7,9,0,4,2] [] [] t63901 = true := by
  dsimp only [t63901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101871_ok]
  decide +kernel
def t63900 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t63900_ok : checkTreeNode 12 85 10 [1,0,8,5,9,3,7,0,0,4,2] [] [] t63900 = true := by
  decide +kernel
def t63899 : CertTree := (.conflictDup 0 2 5 7)
theorem t63899_ok : checkTreeNode 12 85 10 [1,9,8,5,0,3,7,0,0,4,2] [] [] t63899 = true := by
  decide +kernel
def t63898 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t63898_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,7,0,0,4,2] [9] [] t63898 = true := by
  decide +kernel
def t63897 : CertTree := (.advance 5 7 t101870)
theorem t63897_ok : checkTreeNode 12 85 10 [1,8,0,5,0,3,7,0,0,4,2] [] [] t63897 = true := by
  dsimp only [t63897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101870_ok]
  decide +kernel
def t63896 : CertTree := (.conflictDup 3 6 8 11)
theorem t63896_ok : checkTreeNode 12 85 10 [1,0,0,5,7,3,0,8,9,4,2] [] [] t63896 = true := by
  decide +kernel
def t63895 : CertTree := (.conflictDup 3 5 5 7)
theorem t63895_ok : checkTreeNode 12 85 10 [1,0,0,5,7,3,9,8,0,4,2] [] [] t63895 = true := by
  decide +kernel
def t63894 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t63894_ok : checkTreeNode 12 85 10 [1,0,9,5,7,3,0,8,0,4,2] [] [] t63894 = true := by
  decide +kernel
def t63893 : CertTree := (.conflictDup 0 2 4 6)
theorem t63893_ok : checkTreeNode 12 85 10 [1,9,0,5,7,3,0,8,0,4,2] [] [] t63893 = true := by
  decide +kernel
def t63892 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t63892_ok : checkTreeNode 12 85 10 [1,0,0,5,7,3,0,8,0,4,2] [9] [] t63892 = true := by
  decide +kernel
def t63891 : CertTree := (.advance 4 6 t101869)
theorem t63891_ok : checkTreeNode 12 85 10 [1,8,0,5,7,3,0,0,0,4,2] [] [] t63891 = true := by
  dsimp only [t63891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101869_ok]
  decide +kernel
def t63890 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63890_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,0,8,9,4,2] [] [] t63890 = true := by
  decide +kernel
def t63889 : CertTree := (.conflictDup 2 4 5 7)
theorem t63889_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,9,8,0,4,2] [] [] t63889 = true := by
  decide +kernel
def t63888 : CertTree := (.conflictDup 2 4 4 6)
theorem t63888_ok : checkTreeNode 12 85 10 [1,0,7,5,9,3,0,8,0,4,2] [] [] t63888 = true := by
  decide +kernel
def t63887 : CertTree := (.advance 0 2 t101868)
theorem t63887_ok : checkTreeNode 12 85 10 [1,9,7,5,0,3,0,8,0,4,2] [] [] t63887 = true := by
  dsimp only [t63887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101868_ok]
  decide +kernel
def t63886 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63886_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,0,8,0,4,2] [9] [] t63886 = true := by
  decide +kernel
def t63885 : CertTree := (.branch false t101864 [(1,t101865),(4,t101866),(7,t101867)])
theorem t63885_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,8,0,9,4,2] [] [] t63885 = true := by
  dsimp only [t63885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101864_ok,t101865_ok,t101866_ok,t101867_ok]
  decide +kernel
def t63884 : CertTree := (.branch false t101860 [(1,t101861),(4,t101862),(8,t101863)])
theorem t63884_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,8,9,0,4,2] [] [] t63884 = true := by
  dsimp only [t63884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101860_ok,t101861_ok,t101862_ok,t101863_ok]
  decide +kernel
def t63883 : CertTree := (.conflictDup 2 4 4 6)
theorem t63883_ok : checkTreeNode 12 85 10 [1,0,7,5,9,3,8,0,0,4,2] [] [] t63883 = true := by
  decide +kernel
def t63882 : CertTree := (.advance 0 2 t101859)
theorem t63882_ok : checkTreeNode 12 85 10 [1,9,7,5,0,3,8,0,0,4,2] [] [] t63882 = true := by
  dsimp only [t63882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101859_ok]
  decide +kernel
def t63881 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t63881_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,8,0,0,4,2] [9] [] t63881 = true := by
  decide +kernel
def t63880 : CertTree := (.branch false t101854 [(2,t101855),(4,t101856),(6,t101857),(7,t101858)])
theorem t63880_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,0,9,4,2] [] [] t63880 = true := by
  dsimp only [t63880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101854_ok,t101855_ok,t101856_ok,t101857_ok,t101858_ok]
  decide +kernel
def t63879 : CertTree := (.branch false t101849 [(2,t101850),(4,t101851),(6,t101852),(8,t101853)])
theorem t63879_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,9,0,4,2] [] [] t63879 = true := by
  dsimp only [t63879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101849_ok,t101850_ok,t101851_ok,t101852_ok,t101853_ok]
  decide +kernel
def t63878 : CertTree := (.branch false t101844 [(2,t101845),(4,t101846),(7,t101847),(8,t101848)])
theorem t63878_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,9,0,0,4,2] [] [] t63878 = true := by
  dsimp only [t63878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101844_ok,t101845_ok,t101846_ok,t101847_ok,t101848_ok]
  decide +kernel
def t63877 : CertTree := (.branch false t101839 [(2,t101840),(6,t101841),(7,t101842),(8,t101843)])
theorem t63877_ok : checkTreeNode 12 85 10 [1,7,0,5,9,3,0,0,0,4,2] [] [] t63877 = true := by
  dsimp only [t63877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101839_ok,t101840_ok,t101841_ok,t101842_ok,t101843_ok]
  decide +kernel
def t63876 : CertTree := (.branch false t101834 [(4,t101835),(6,t101836),(7,t101837),(8,t101838)])
theorem t63876_ok : checkTreeNode 12 85 10 [1,7,9,5,0,3,0,0,0,4,2] [] [] t63876 = true := by
  dsimp only [t63876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101834_ok,t101835_ok,t101836_ok,t101837_ok,t101838_ok]
  decide +kernel
def t63875 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t63875_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,0,0,4,2] [9] [] t63875 = true := by
  decide +kernel
def t63109 : CertTree := (.branch false t101065 [(2,t101066),(3,t101067),(4,t101068),(6,t101069)])
theorem t63109_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,9,7,6,2] [] [] t63109 = true := by
  dsimp only [t63109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101065_ok,t101066_ok,t101067_ok,t101068_ok,t101069_ok]
  decide +kernel
def t63108 : CertTree := (.branch false t101060 [(2,t101061),(3,t101062),(4,t101063),(7,t101064)])
theorem t63108_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,9,0,7,6,2] [] [] t63108 = true := by
  dsimp only [t63108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101060_ok,t101061_ok,t101062_ok,t101063_ok,t101064_ok]
  decide +kernel
def t63107 : CertTree := (.branch false t101055 [(2,t101056),(3,t101057),(6,t101058),(7,t101059)])
theorem t63107_ok : checkTreeNode 12 85 10 [1,4,0,0,9,3,0,0,7,6,2] [] [] t63107 = true := by
  dsimp only [t63107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101055_ok,t101056_ok,t101057_ok,t101058_ok,t101059_ok]
  decide +kernel
def t63106 : CertTree := (.branch false t101050 [(2,t101051),(4,t101052),(6,t101053),(7,t101054)])
theorem t63106_ok : checkTreeNode 12 85 10 [1,4,0,9,0,3,0,0,7,6,2] [] [] t63106 = true := by
  dsimp only [t63106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101050_ok,t101051_ok,t101052_ok,t101053_ok,t101054_ok]
  decide +kernel
def t63105 : CertTree := (.conflictDup 1 3 8 10)
theorem t63105_ok : checkTreeNode 12 85 10 [1,4,9,0,0,3,0,0,7,6,2] [] [] t63105 = true := by
  decide +kernel
def t63104 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t63104_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,0,7,6,2] [9] [] t63104 = true := by
  decide +kernel
def t34116 : CertTree := (.branch false t63908 [(1,t63909),(2,t63910),(4,t63911),(7,t63912)])
theorem t34116_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,7,0,8,4,2] [] [] t34116 = true := by
  dsimp only [t34116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63908_ok,t63909_ok,t63910_ok,t63911_ok,t63912_ok]
  decide +kernel
def t34115 : CertTree := (.branch false t63903 [(1,t63904),(2,t63905),(4,t63906),(8,t63907)])
theorem t34115_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,7,8,0,4,2] [] [] t34115 = true := by
  dsimp only [t34115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63903_ok,t63904_ok,t63905_ok,t63906_ok,t63907_ok]
  decide +kernel
def t34114 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t34114_ok : checkTreeNode 12 85 9 [1,0,0,5,8,3,7,0,0,4,2] [] [] t34114 = true := by
  decide +kernel
def t34113 : CertTree := (.branch false t63898 [(1,t63899),(4,t63900),(7,t63901),(8,t63902)])
theorem t34113_ok : checkTreeNode 12 85 9 [1,0,8,5,0,3,7,0,0,4,2] [] [] t34113 = true := by
  dsimp only [t34113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63898_ok,t63899_ok,t63900_ok,t63901_ok,t63902_ok]
  decide +kernel
def t34112 : CertTree := (.advance 0 2 t63897)
theorem t34112_ok : checkTreeNode 12 85 9 [1,8,0,5,0,3,7,0,0,4,2] [] [] t34112 = true := by
  dsimp only [t34112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63897_ok]
  decide +kernel
def t34111 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t34111_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,7,0,0,4,2] [8] [] t34111 = true := by
  decide +kernel
def t34110 : CertTree := (.conflictDup 3 5 8 10)
theorem t34110_ok : checkTreeNode 12 85 9 [1,0,0,5,7,3,0,0,8,4,2] [] [] t34110 = true := by
  decide +kernel
def t34109 : CertTree := (.branch false t63892 [(1,t63893),(2,t63894),(6,t63895),(8,t63896)])
theorem t34109_ok : checkTreeNode 12 85 9 [1,0,0,5,7,3,0,8,0,4,2] [] [] t34109 = true := by
  dsimp only [t34109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63892_ok,t63893_ok,t63894_ok,t63895_ok,t63896_ok]
  decide +kernel
def t34108 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t34108_ok : checkTreeNode 12 85 9 [1,0,0,5,7,3,8,0,0,4,2] [] [] t34108 = true := by
  decide +kernel
def t34107 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t34107_ok : checkTreeNode 12 85 9 [1,0,8,5,7,3,0,0,0,4,2] [] [] t34107 = true := by
  decide +kernel
def t34106 : CertTree := (.advance 0 2 t63891)
theorem t34106_ok : checkTreeNode 12 85 9 [1,8,0,5,7,3,0,0,0,4,2] [] [] t34106 = true := by
  dsimp only [t34106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63891_ok]
  decide +kernel
def t34105 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t34105_ok : checkTreeNode 12 85 9 [1,0,0,5,7,3,0,0,0,4,2] [8] [] t34105 = true := by
  decide +kernel
def t34104 : CertTree := (.conflictDup 2 4 8 10)
theorem t34104_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,0,0,8,4,2] [] [] t34104 = true := by
  decide +kernel
def t34103 : CertTree := (.branch false t63886 [(1,t63887),(4,t63888),(6,t63889),(8,t63890)])
theorem t34103_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,0,8,0,4,2] [] [] t34103 = true := by
  dsimp only [t34103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63886_ok,t63887_ok,t63888_ok,t63889_ok,t63890_ok]
  decide +kernel
def t34102 : CertTree := (.branch false t63881 [(1,t63882),(4,t63883),(7,t63884),(8,t63885)])
theorem t34102_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,8,0,0,4,2] [] [] t34102 = true := by
  dsimp only [t34102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63881_ok,t63882_ok,t63883_ok,t63884_ok,t63885_ok]
  decide +kernel
def t34101 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t34101_ok : checkTreeNode 12 85 9 [1,0,7,5,8,3,0,0,0,4,2] [] [] t34101 = true := by
  decide +kernel
def t34100 : CertTree := (.dual 4 [(1,p 0x174d120e61a3148)] [])
theorem t34100_ok : checkTreeNode 12 85 9 [1,8,7,5,0,3,0,0,0,4,2] [] [] t34100 = true := by
  decide +kernel
def t34099 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t34099_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,0,0,0,4,2] [8] [] t34099 = true := by
  decide +kernel
def t34098 : CertTree := (.branch false t63875 [(2,t63876),(4,t63877),(6,t63878),(7,t63879),(8,t63880)])
theorem t34098_ok : checkTreeNode 12 85 9 [1,7,0,5,0,3,0,0,0,4,2] [] [] t34098 = true := by
  dsimp only [t34098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63875_ok,t63876_ok,t63877_ok,t63878_ok,t63879_ok,t63880_ok]
  decide +kernel
def t33664 : CertTree := (.branch false t63104 [(2,t63105),(3,t63106),(4,t63107),(6,t63108),(7,t63109)])
theorem t33664_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,0,7,6,2] [] [] t33664 = true := by
  dsimp only [t33664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63104_ok,t63105_ok,t63106_ok,t63107_ok,t63108_ok,t63109_ok]
  decide +kernel
def t17211 : CertTree := (.branch false t34111 [(1,t34112),(2,t34113),(4,t34114),(7,t34115),(8,t34116)])
theorem t17211_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,7,0,0,4,2] [] [] t17211 = true := by
  dsimp only [t17211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34111_ok,t34112_ok,t34113_ok,t34114_ok,t34115_ok,t34116_ok]
  decide +kernel
def t17210 : CertTree := (.branch false t34105 [(1,t34106),(2,t34107),(6,t34108),(7,t34109),(8,t34110)])
theorem t17210_ok : checkTreeNode 12 85 8 [1,0,0,5,7,3,0,0,0,4,2] [] [] t17210 = true := by
  dsimp only [t17210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34105_ok,t34106_ok,t34107_ok,t34108_ok,t34109_ok,t34110_ok]
  decide +kernel
def t17209 : CertTree := (.branch false t34099 [(1,t34100),(4,t34101),(6,t34102),(7,t34103),(8,t34104)])
theorem t17209_ok : checkTreeNode 12 85 8 [1,0,7,5,0,3,0,0,0,4,2] [] [] t17209 = true := by
  dsimp only [t17209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34099_ok,t34100_ok,t34101_ok,t34102_ok,t34103_ok,t34104_ok]
  decide +kernel
def t17208 : CertTree := (.advance 0 2 t34098)
theorem t17208_ok : checkTreeNode 12 85 8 [1,7,0,5,0,3,0,0,0,4,2] [] [] t17208 = true := by
  dsimp only [t17208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34098_ok]
  decide +kernel
def t17207 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t17207_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,0,0,4,2] [7] [] t17207 = true := by
  decide +kernel
def t16885 : CertTree := (.advance 9 11 t33664)
theorem t16885_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,0,7,6,2] [] [] t16885 = true := by
  dsimp only [t16885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33664_ok]
  decide +kernel
end Pure12L85
