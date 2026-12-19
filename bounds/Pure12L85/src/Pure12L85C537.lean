import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208768 : CertTree := (.conflictDup 0 6 6 11)
theorem t208768_ok : checkTreeNode 12 85 16 [1,4,12,15,3,7,14,9,11,2,6] [] [] t208768 = true := by
  decide +kernel
def t208767 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208767_ok : checkTreeNode 12 85 16 [1,4,12,0,3,7,14,9,11,2,6] [15] [] t208767 = true := by
  decide +kernel
def t203331 : CertTree := (.conflictDup 3 6 8 11)
theorem t203331_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,11,7,14,2,6] [] [] t203331 = true := by
  decide +kernel
def t203330 : CertTree := (.conflictDup 1 3 6 8)
theorem t203330_ok : checkTreeNode 12 85 15 [1,4,14,10,3,9,11,7,0,2,6] [] [] t203330 = true := by
  decide +kernel
def t203329 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203329_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,11,7,0,2,6] [14] [] t203329 = true := by
  decide +kernel
def t203328 : CertTree := (.conflictDup 3 6 7 10)
theorem t203328_ok : checkTreeNode 12 85 15 [1,4,0,10,3,12,7,14,9,2,6] [] [] t203328 = true := by
  decide +kernel
def t203327 : CertTree := (.conflictDup 0 3 5 7)
theorem t203327_ok : checkTreeNode 12 85 15 [1,4,14,10,3,12,7,0,9,2,6] [] [] t203327 = true := by
  decide +kernel
def t203326 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203326_ok : checkTreeNode 12 85 15 [1,4,0,10,3,12,7,0,9,2,6] [14] [] t203326 = true := by
  decide +kernel
def t203325 : CertTree := (.conflictDup 3 6 8 11)
theorem t203325_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,7,11,14,2,6] [] [] t203325 = true := by
  decide +kernel
def t203324 : CertTree := (.conflictDup 1 3 6 8)
theorem t203324_ok : checkTreeNode 12 85 15 [1,4,14,10,3,9,7,11,0,2,6] [] [] t203324 = true := by
  decide +kernel
def t203323 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203323_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,7,11,0,2,6] [14] [] t203323 = true := by
  decide +kernel
def t203322 : CertTree := (.branch false t208767 [(3,t208768)])
theorem t203322_ok : checkTreeNode 12 85 15 [1,4,12,0,3,7,14,9,11,2,6] [] [] t203322 = true := by
  dsimp only [t203322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208767_ok,t208768_ok]
  decide +kernel
def t203321 : CertTree := (.conflictDup 0 3 3 5)
theorem t203321_ok : checkTreeNode 12 85 15 [1,4,12,14,3,7,0,9,11,2,6] [] [] t203321 = true := by
  decide +kernel
def t203320 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t203320_ok : checkTreeNode 12 85 15 [1,4,12,0,3,7,0,9,11,2,6] [14] [] t203320 = true := by
  decide +kernel
def t190603 : CertTree := (.conflictDup 4 7 7 10)
theorem t190603_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,10,7,13,2,6] [] [] t190603 = true := by
  decide +kernel
def t190602 : CertTree := (.conflictDup 1 3 6 8)
theorem t190602_ok : checkTreeNode 12 85 14 [1,4,13,11,3,9,10,7,0,2,6] [] [] t190602 = true := by
  decide +kernel
def t190601 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190601_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,10,7,0,2,6] [13] [] t190601 = true := by
  decide +kernel
def t190600 : CertTree := (.conflictDup 1 3 8 10)
theorem t190600_ok : checkTreeNode 12 85 14 [1,4,11,0,3,9,10,7,13,2,6] [] [] t190600 = true := by
  decide +kernel
def t190599 : CertTree := (.conflictDup 0 4 4 8)
theorem t190599_ok : checkTreeNode 12 85 14 [1,4,11,13,3,9,10,7,0,2,6] [] [] t190599 = true := by
  decide +kernel
def t190598 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190598_ok : checkTreeNode 12 85 14 [1,4,11,0,3,9,10,7,0,2,6] [13] [] t190598 = true := by
  decide +kernel
def t190597 : CertTree := (.branch false t203329 [(2,t203330),(8,t203331)])
theorem t190597_ok : checkTreeNode 12 85 14 [1,4,0,10,3,9,11,7,0,2,6] [] [] t190597 = true := by
  dsimp only [t190597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203329_ok,t203330_ok,t203331_ok]
  decide +kernel
def t190596 : CertTree := (.conflictDup 0 3 8 10)
theorem t190596_ok : checkTreeNode 12 85 14 [1,4,10,0,3,9,11,7,13,2,6] [] [] t190596 = true := by
  decide +kernel
def t190595 : CertTree := (.conflictDup 1 4 5 8)
theorem t190595_ok : checkTreeNode 12 85 14 [1,4,10,13,3,9,11,7,0,2,6] [] [] t190595 = true := by
  decide +kernel
def t190594 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190594_ok : checkTreeNode 12 85 14 [1,4,10,0,3,9,11,7,0,2,6] [13] [] t190594 = true := by
  decide +kernel
def t190593 : CertTree := (.branch false t203326 [(2,t203327),(7,t203328)])
theorem t190593_ok : checkTreeNode 12 85 14 [1,4,0,10,3,12,7,0,9,2,6] [] [] t190593 = true := by
  dsimp only [t190593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203326_ok,t203327_ok,t203328_ok]
  decide +kernel
def t190592 : CertTree := (.conflictDup 3 6 7 9)
theorem t190592_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,7,10,13,2,6] [] [] t190592 = true := by
  decide +kernel
def t190591 : CertTree := (.conflictDup 1 3 6 8)
theorem t190591_ok : checkTreeNode 12 85 14 [1,4,13,11,3,9,7,10,0,2,6] [] [] t190591 = true := by
  decide +kernel
def t190590 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190590_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,7,10,0,2,6] [13] [] t190590 = true := by
  decide +kernel
def t190589 : CertTree := (.branch false t203323 [(2,t203324),(8,t203325)])
theorem t190589_ok : checkTreeNode 12 85 14 [1,4,0,10,3,9,7,11,0,2,6] [] [] t190589 = true := by
  dsimp only [t190589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203323_ok,t203324_ok,t203325_ok]
  decide +kernel
def t190588 : CertTree := (.branch false t203320 [(3,t203321),(6,t203322)])
theorem t190588_ok : checkTreeNode 12 85 14 [1,4,12,0,3,7,0,9,11,2,6] [] [] t190588 = true := by
  dsimp only [t190588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203320_ok,t203321_ok,t203322_ok]
  decide +kernel
def t190587 : CertTree := (.conflictDup 4 7 8 11)
theorem t190587_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,11,9,13,2,6] [] [] t190587 = true := by
  decide +kernel
def t190586 : CertTree := (.conflictDup 0 3 5 7)
theorem t190586_ok : checkTreeNode 12 85 14 [1,4,13,12,3,7,11,9,0,2,6] [] [] t190586 = true := by
  decide +kernel
def t190585 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190585_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,11,9,0,2,6] [13] [] t190585 = true := by
  decide +kernel
def t190584 : CertTree := (.conflictDup 4 7 8 11)
theorem t190584_ok : checkTreeNode 12 85 14 [1,4,12,0,3,7,11,9,13,2,6] [] [] t190584 = true := by
  decide +kernel
def t190583 : CertTree := (.conflictDup 0 4 4 8)
theorem t190583_ok : checkTreeNode 12 85 14 [1,4,12,13,3,7,11,9,0,2,6] [] [] t190583 = true := by
  decide +kernel
def t190582 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190582_ok : checkTreeNode 12 85 14 [1,4,12,0,3,7,11,9,0,2,6] [13] [] t190582 = true := by
  decide +kernel
def t190581 : CertTree := (.conflictDup 6 8 8 11)
theorem t190581_ok : checkTreeNode 12 85 14 [1,4,11,0,3,7,12,9,13,2,6] [] [] t190581 = true := by
  decide +kernel
def t190580 : CertTree := (.conflictDup 1 4 5 8)
theorem t190580_ok : checkTreeNode 12 85 14 [1,4,11,13,3,7,12,9,0,2,6] [] [] t190580 = true := by
  decide +kernel
def t190579 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190579_ok : checkTreeNode 12 85 14 [1,4,11,0,3,7,12,9,0,2,6] [13] [] t190579 = true := by
  decide +kernel
def t190578 : CertTree := (.conflictDup 3 5 8 10)
theorem t190578_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,9,11,13,2,6] [] [] t190578 = true := by
  decide +kernel
def t190577 : CertTree := (.conflictDup 0 4 4 8)
theorem t190577_ok : checkTreeNode 12 85 14 [1,4,13,12,3,7,9,11,0,2,6] [] [] t190577 = true := by
  decide +kernel
def t190576 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190576_ok : checkTreeNode 12 85 14 [1,4,0,12,3,7,9,11,0,2,6] [13] [] t190576 = true := by
  decide +kernel
def t165350 : CertTree := (.conflictDup 3 5 8 10)
theorem t165350_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,9,7,12,2,6] [] [] t165350 = true := by
  decide +kernel
def t165349 : CertTree := (.conflictDup 1 3 6 8)
theorem t165349_ok : checkTreeNode 12 85 13 [1,4,12,11,3,10,9,7,0,2,6] [] [] t165349 = true := by
  decide +kernel
def t165348 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165348_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,9,7,0,2,6] [12] [] t165348 = true := by
  decide +kernel
def t165347 : CertTree := (.branch false t190601 [(2,t190602),(8,t190603)])
theorem t165347_ok : checkTreeNode 12 85 13 [1,4,0,11,3,9,10,7,0,2,6] [] [] t165347 = true := by
  dsimp only [t165347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190601_ok,t190602_ok,t190603_ok]
  decide +kernel
def t165346 : CertTree := (.branch false t190598 [(3,t190599),(8,t190600)])
theorem t165346_ok : checkTreeNode 12 85 13 [1,4,11,0,3,9,10,7,0,2,6] [] [] t165346 = true := by
  dsimp only [t165346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190598_ok,t190599_ok,t190600_ok]
  decide +kernel
def t165345 : CertTree := (.advance 3 5 t190597)
theorem t165345_ok : checkTreeNode 12 85 13 [1,4,0,10,3,9,11,7,0,2,6] [] [] t165345 = true := by
  dsimp only [t165345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190597_ok]
  decide +kernel
def t165344 : CertTree := (.branch false t190594 [(3,t190595),(8,t190596)])
theorem t165344_ok : checkTreeNode 12 85 13 [1,4,10,0,3,9,11,7,0,2,6] [] [] t165344 = true := by
  dsimp only [t165344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190594_ok,t190595_ok,t190596_ok]
  decide +kernel
def t165343 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t165343_ok : checkTreeNode 12 85 13 [1,4,0,10,3,0,7,12,9,2,6] [] [] t165343 = true := by
  decide +kernel
def t165342 : CertTree := (.advance 3 5 t190593)
theorem t165342_ok : checkTreeNode 12 85 13 [1,4,0,10,3,12,7,0,9,2,6] [] [] t165342 = true := by
  dsimp only [t165342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190593_ok]
  decide +kernel
def t165341 : CertTree := (.conflictDup 0 3 8 11)
theorem t165341_ok : checkTreeNode 12 85 13 [1,4,12,10,3,0,7,0,9,2,6] [] [] t165341 = true := by
  decide +kernel
def t165340 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165340_ok : checkTreeNode 12 85 13 [1,4,0,10,3,0,7,0,9,2,6] [12] [] t165340 = true := by
  decide +kernel
def t165339 : CertTree := (.conflictDup 4 7 8 11)
theorem t165339_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,7,9,12,2,6] [] [] t165339 = true := by
  decide +kernel
def t165338 : CertTree := (.conflictDup 1 3 6 8)
theorem t165338_ok : checkTreeNode 12 85 13 [1,4,12,11,3,10,7,9,0,2,6] [] [] t165338 = true := by
  decide +kernel
def t165337 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165337_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,7,9,0,2,6] [12] [] t165337 = true := by
  decide +kernel
def t165336 : CertTree := (.branch false t190590 [(2,t190591),(8,t190592)])
theorem t165336_ok : checkTreeNode 12 85 13 [1,4,0,11,3,9,7,10,0,2,6] [] [] t165336 = true := by
  dsimp only [t165336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190590_ok,t190591_ok,t190592_ok]
  decide +kernel
def t165335 : CertTree := (.advance 3 5 t190589)
theorem t165335_ok : checkTreeNode 12 85 13 [1,4,0,10,3,9,7,11,0,2,6] [] [] t165335 = true := by
  dsimp only [t165335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190589_ok]
  decide +kernel
def t165334 : CertTree := (.conflictDup 5 7 8 11)
theorem t165334_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,12,9,11,2,6] [] [] t165334 = true := by
  decide +kernel
def t165333 : CertTree := (.conflictDup 3 6 7 10)
theorem t165333_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,0,9,11,2,6] [] [] t165333 = true := by
  decide +kernel
def t165332 : CertTree := (.advance 8 10 t190588)
theorem t165332_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,0,9,11,2,6] [] [] t165332 = true := by
  dsimp only [t165332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190588_ok]
  decide +kernel
def t165331 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t165331_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,0,9,11,2,6] [12] [] t165331 = true := by
  decide +kernel
def t165330 : CertTree := (.conflictDup 6 8 8 11)
theorem t165330_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,11,9,12,2,6] [] [] t165330 = true := by
  decide +kernel
def t165329 : CertTree := (.branch false t190585 [(2,t190586),(8,t190587)])
theorem t165329_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,11,9,0,2,6] [] [] t165329 = true := by
  dsimp only [t165329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190585_ok,t190586_ok,t190587_ok]
  decide +kernel
def t165328 : CertTree := (.branch false t190582 [(3,t190583),(8,t190584)])
theorem t165328_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,11,9,0,2,6] [] [] t165328 = true := by
  dsimp only [t165328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190582_ok,t190583_ok,t190584_ok]
  decide +kernel
def t165327 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t165327_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,11,9,0,2,6] [12] [] t165327 = true := by
  decide +kernel
def t165326 : CertTree := (.conflictDup 3 5 8 10)
theorem t165326_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,0,9,12,2,6] [] [] t165326 = true := by
  decide +kernel
def t165325 : CertTree := (.conflictDup 3 6 6 8)
theorem t165325_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,12,9,0,2,6] [] [] t165325 = true := by
  decide +kernel
def t165324 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t165324_ok : checkTreeNode 12 85 13 [1,4,12,11,3,7,0,9,0,2,6] [] [] t165324 = true := by
  decide +kernel
def t165323 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165323_ok : checkTreeNode 12 85 13 [1,4,0,11,3,7,0,9,0,2,6] [12] [] t165323 = true := by
  decide +kernel
def t165322 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t165322_ok : checkTreeNode 12 85 13 [1,4,11,0,3,7,0,9,12,2,6] [] [] t165322 = true := by
  decide +kernel
def t165321 : CertTree := (.branch false t190579 [(3,t190580),(8,t190581)])
theorem t165321_ok : checkTreeNode 12 85 13 [1,4,11,0,3,7,12,9,0,2,6] [] [] t165321 = true := by
  dsimp only [t165321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190579_ok,t190580_ok,t190581_ok]
  decide +kernel
def t165320 : CertTree := (.conflictDup 1 3 3 5)
theorem t165320_ok : checkTreeNode 12 85 13 [1,4,11,12,3,7,0,9,0,2,6] [] [] t165320 = true := by
  decide +kernel
def t165319 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165319_ok : checkTreeNode 12 85 13 [1,4,11,0,3,7,0,9,0,2,6] [12] [] t165319 = true := by
  decide +kernel
def t165318 : CertTree := (.conflictDup 6 8 8 11)
theorem t165318_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,9,11,12,2,6] [] [] t165318 = true := by
  decide +kernel
def t165317 : CertTree := (.branch false t190576 [(2,t190577),(8,t190578)])
theorem t165317_ok : checkTreeNode 12 85 13 [1,4,0,12,3,7,9,11,0,2,6] [] [] t165317 = true := by
  dsimp only [t165317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190576_ok,t190577_ok,t190578_ok]
  decide +kernel
def t165316 : CertTree := (.conflictDup 1 3 5 7)
theorem t165316_ok : checkTreeNode 12 85 13 [1,4,12,0,3,7,9,11,0,2,6] [] [] t165316 = true := by
  decide +kernel
def t165315 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t165315_ok : checkTreeNode 12 85 13 [1,4,0,0,3,7,9,11,0,2,6] [12] [] t165315 = true := by
  decide +kernel
def t128758 : CertTree := (.conflictDup 5 7 8 11)
theorem t128758_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,9,7,11,2,6] [] [] t128758 = true := by
  decide +kernel
def t128757 : CertTree := (.branch false t165348 [(2,t165349),(8,t165350)])
theorem t128757_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,9,7,0,2,6] [] [] t128757 = true := by
  dsimp only [t128757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165348_ok,t165349_ok,t165350_ok]
  decide +kernel
def t128756 : CertTree := (.conflictDup 0 3 6 8)
theorem t128756_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,9,7,0,2,6] [] [] t128756 = true := by
  decide +kernel
def t128755 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128755_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,9,7,0,2,6] [11] [] t128755 = true := by
  decide +kernel
def t128754 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t128754_ok : checkTreeNode 12 85 12 [1,4,10,0,3,0,9,7,11,2,6] [] [] t128754 = true := by
  decide +kernel
def t128753 : CertTree := (.conflictDup 1 3 4 6)
theorem t128753_ok : checkTreeNode 12 85 12 [1,4,10,0,3,11,9,7,0,2,6] [] [] t128753 = true := by
  decide +kernel
def t128752 : CertTree := (.conflictDup 1 3 3 5)
theorem t128752_ok : checkTreeNode 12 85 12 [1,4,10,11,3,0,9,7,0,2,6] [] [] t128752 = true := by
  decide +kernel
def t128751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128751_ok : checkTreeNode 12 85 12 [1,4,10,0,3,0,9,7,0,2,6] [11] [] t128751 = true := by
  decide +kernel
def t128750 : CertTree := (.conflictDup 5 7 8 11)
theorem t128750_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,10,7,11,2,6] [] [] t128750 = true := by
  decide +kernel
def t128749 : CertTree := (.advance 4 6 t165347)
theorem t128749_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,10,7,0,2,6] [] [] t128749 = true := by
  dsimp only [t128749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165347_ok]
  decide +kernel
def t128748 : CertTree := (.advance 4 6 t165346)
theorem t128748_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,10,7,0,2,6] [] [] t128748 = true := by
  dsimp only [t128748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165346_ok]
  decide +kernel
def t128747 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128747_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,10,7,0,2,6] [11] [] t128747 = true := by
  decide +kernel
def t128746 : CertTree := (.conflictDup 3 5 8 10)
theorem t128746_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,0,7,11,2,6] [] [] t128746 = true := by
  decide +kernel
def t128745 : CertTree := (.advance 4 6 t165345)
theorem t128745_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,11,7,0,2,6] [] [] t128745 = true := by
  dsimp only [t128745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165345_ok]
  decide +kernel
def t128744 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t128744_ok : checkTreeNode 12 85 12 [1,4,11,10,3,9,0,7,0,2,6] [] [] t128744 = true := by
  decide +kernel
def t128743 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128743_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,0,7,0,2,6] [11] [] t128743 = true := by
  decide +kernel
def t128742 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t128742_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,0,7,11,2,6] [] [] t128742 = true := by
  decide +kernel
def t128741 : CertTree := (.advance 4 6 t165344)
theorem t128741_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,11,7,0,2,6] [] [] t128741 = true := by
  dsimp only [t128741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165344_ok]
  decide +kernel
def t128740 : CertTree := (.conflictDup 1 3 3 5)
theorem t128740_ok : checkTreeNode 12 85 12 [1,4,10,11,3,9,0,7,0,2,6] [] [] t128740 = true := by
  decide +kernel
def t128739 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128739_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,0,7,0,2,6] [11] [] t128739 = true := by
  decide +kernel
def t128738 : CertTree := (.conflictDup 4 6 8 10)
theorem t128738_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,0,7,11,2,6] [] [] t128738 = true := by
  decide +kernel
def t128737 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t128737_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,11,7,0,2,6] [] [] t128737 = true := by
  decide +kernel
def t128736 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t128736_ok : checkTreeNode 12 85 12 [1,4,11,9,3,10,0,7,0,2,6] [] [] t128736 = true := by
  decide +kernel
def t128735 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128735_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,0,7,0,2,6] [11] [] t128735 = true := by
  decide +kernel
def t128734 : CertTree := (.conflictDup 1 3 8 10)
theorem t128734_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,10,7,11,2,6] [] [] t128734 = true := by
  decide +kernel
def t128733 : CertTree := (.conflictDup 0 3 4 6)
theorem t128733_ok : checkTreeNode 12 85 12 [1,4,9,0,3,11,10,7,0,2,6] [] [] t128733 = true := by
  decide +kernel
def t128732 : CertTree := (.conflictDup 0 3 3 5)
theorem t128732_ok : checkTreeNode 12 85 12 [1,4,9,11,3,0,10,7,0,2,6] [] [] t128732 = true := by
  decide +kernel
def t128731 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128731_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,10,7,0,2,6] [11] [] t128731 = true := by
  decide +kernel
def t128730 : CertTree := (.branch false t165340 [(2,t165341),(5,t165342),(7,t165343)])
theorem t128730_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,7,0,9,2,6] [] [] t128730 = true := by
  dsimp only [t128730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165340_ok,t165341_ok,t165342_ok,t165343_ok]
  decide +kernel
def t128729 : CertTree := (.conflictDup 4 6 8 10)
theorem t128729_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,7,9,11,2,6] [] [] t128729 = true := by
  decide +kernel
def t128728 : CertTree := (.branch false t165337 [(2,t165338),(8,t165339)])
theorem t128728_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,7,9,0,2,6] [] [] t128728 = true := by
  dsimp only [t128728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165337_ok,t165338_ok,t165339_ok]
  decide +kernel
def t128727 : CertTree := (.conflictDup 0 3 6 8)
theorem t128727_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,7,9,0,2,6] [] [] t128727 = true := by
  decide +kernel
def t128726 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128726_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,7,9,0,2,6] [11] [] t128726 = true := by
  decide +kernel
def t128725 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t128725_ok : checkTreeNode 12 85 12 [1,4,10,0,3,0,7,9,11,2,6] [] [] t128725 = true := by
  decide +kernel
def t128724 : CertTree := (.conflictDup 1 3 4 6)
theorem t128724_ok : checkTreeNode 12 85 12 [1,4,10,0,3,11,7,9,0,2,6] [] [] t128724 = true := by
  decide +kernel
def t128723 : CertTree := (.conflictDup 1 3 3 5)
theorem t128723_ok : checkTreeNode 12 85 12 [1,4,10,11,3,0,7,9,0,2,6] [] [] t128723 = true := by
  decide +kernel
def t128722 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128722_ok : checkTreeNode 12 85 12 [1,4,10,0,3,0,7,9,0,2,6] [11] [] t128722 = true := by
  decide +kernel
def t128721 : CertTree := (.conflictDup 4 7 8 11)
theorem t128721_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,7,10,11,2,6] [] [] t128721 = true := by
  decide +kernel
def t128720 : CertTree := (.advance 4 6 t165336)
theorem t128720_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,7,10,0,2,6] [] [] t128720 = true := by
  dsimp only [t128720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165336_ok]
  decide +kernel
def t128719 : CertTree := (.conflictDup 0 3 5 7)
theorem t128719_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,7,10,0,2,6] [] [] t128719 = true := by
  decide +kernel
def t128718 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128718_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,7,10,0,2,6] [11] [] t128718 = true := by
  decide +kernel
def t128717 : CertTree := (.conflictDup 4 7 8 11)
theorem t128717_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,7,0,11,2,6] [] [] t128717 = true := by
  decide +kernel
def t128716 : CertTree := (.advance 4 6 t165335)
theorem t128716_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,7,11,0,2,6] [] [] t128716 = true := by
  dsimp only [t128716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165335_ok]
  decide +kernel
def t128715 : CertTree := (.conflictDup 0 3 5 7)
theorem t128715_ok : checkTreeNode 12 85 12 [1,4,11,10,3,9,7,0,0,2,6] [] [] t128715 = true := by
  decide +kernel
def t128714 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128714_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,7,0,0,2,6] [11] [] t128714 = true := by
  decide +kernel
def t128713 : CertTree := (.conflictDup 4 6 8 10)
theorem t128713_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,7,0,11,2,6] [] [] t128713 = true := by
  decide +kernel
def t128712 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t128712_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,7,11,0,2,6] [] [] t128712 = true := by
  decide +kernel
def t128711 : CertTree := (.conflictDup 2 4 4 7)
theorem t128711_ok : checkTreeNode 12 85 12 [1,4,11,9,3,10,7,0,0,2,6] [] [] t128711 = true := by
  decide +kernel
def t128710 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128710_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,7,0,0,2,6] [11] [] t128710 = true := by
  decide +kernel
def t128709 : CertTree := (.conflictDup 1 3 8 10)
theorem t128709_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,7,10,11,2,6] [] [] t128709 = true := by
  decide +kernel
def t128708 : CertTree := (.conflictDup 0 3 4 6)
theorem t128708_ok : checkTreeNode 12 85 12 [1,4,9,0,3,11,7,10,0,2,6] [] [] t128708 = true := by
  decide +kernel
def t128707 : CertTree := (.conflictDup 0 3 3 5)
theorem t128707_ok : checkTreeNode 12 85 12 [1,4,9,11,3,0,7,10,0,2,6] [] [] t128707 = true := by
  decide +kernel
def t128706 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128706_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,7,10,0,2,6] [11] [] t128706 = true := by
  decide +kernel
def t128705 : CertTree := (.branch false t165331 [(2,t165332),(3,t165333),(6,t165334)])
theorem t128705_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,0,9,11,2,6] [] [] t128705 = true := by
  dsimp only [t128705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165331_ok,t165332_ok,t165333_ok,t165334_ok]
  decide +kernel
def t128704 : CertTree := (.branch false t165327 [(2,t165328),(3,t165329),(8,t165330)])
theorem t128704_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,11,9,0,2,6] [] [] t128704 = true := by
  dsimp only [t128704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165327_ok,t165328_ok,t165329_ok,t165330_ok]
  decide +kernel
def t128703 : CertTree := (.branch false t165323 [(2,t165324),(6,t165325),(8,t165326)])
theorem t128703_ok : checkTreeNode 12 85 12 [1,4,0,11,3,7,0,9,0,2,6] [] [] t128703 = true := by
  dsimp only [t128703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165323_ok,t165324_ok,t165325_ok,t165326_ok]
  decide +kernel
def t128702 : CertTree := (.branch false t165319 [(3,t165320),(6,t165321),(8,t165322)])
theorem t128702_ok : checkTreeNode 12 85 12 [1,4,11,0,3,7,0,9,0,2,6] [] [] t128702 = true := by
  dsimp only [t128702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165319_ok,t165320_ok,t165321_ok,t165322_ok]
  decide +kernel
def t128701 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t128701_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,0,9,0,2,6] [11] [] t128701 = true := by
  decide +kernel
def t128700 : CertTree := (.conflictDup 4 7 8 11)
theorem t128700_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,9,0,11,2,6] [] [] t128700 = true := by
  decide +kernel
def t128699 : CertTree := (.branch false t165315 [(2,t165316),(3,t165317),(8,t165318)])
theorem t128699_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,9,11,0,2,6] [] [] t128699 = true := by
  dsimp only [t128699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165315_ok,t165316_ok,t165317_ok,t165318_ok]
  decide +kernel
def t128698 : CertTree := (.dual 3 [(1,p 0xba2420e1c318818c2)] [])
theorem t128698_ok : checkTreeNode 12 85 12 [1,4,0,11,3,7,9,0,0,2,6] [] [] t128698 = true := by
  decide +kernel
def t128697 : CertTree := (.conflictDup 0 3 5 7)
theorem t128697_ok : checkTreeNode 12 85 12 [1,4,11,0,3,7,9,0,0,2,6] [] [] t128697 = true := by
  decide +kernel
def t128696 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t128696_ok : checkTreeNode 12 85 12 [1,4,0,0,3,7,9,0,0,2,6] [11] [] t128696 = true := by
  decide +kernel
def t91345 : CertTree := (.dual 16 [(1,p 0x890628f2c518828c2),(2,p 0x78c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t91345_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,9,7,10,2,6] [] [] t91345 = true := by
  decide +kernel
def t91344 : CertTree := (.branch false t128755 [(2,t128756),(3,t128757),(8,t128758)])
theorem t91344_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,9,7,0,2,6] [] [] t91344 = true := by
  dsimp only [t91344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128755_ok,t128756_ok,t128757_ok,t128758_ok]
  decide +kernel
def t91343 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91343_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,9,7,0,2,6] [] [] t91343 = true := by
  decide +kernel
def t91342 : CertTree := (.branch false t128751 [(3,t128752),(5,t128753),(8,t128754)])
theorem t91342_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,9,7,0,2,6] [] [] t91342 = true := by
  dsimp only [t91342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128751_ok,t128752_ok,t128753_ok,t128754_ok]
  decide +kernel
def t91341 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91341_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,9,7,0,2,6] [10] [] t91341 = true := by
  decide +kernel
def t91340 : CertTree := (.conflictDup 4 6 8 10)
theorem t91340_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,0,7,10,2,6] [] [] t91340 = true := by
  decide +kernel
def t91339 : CertTree := (.branch false t128747 [(2,t128748),(3,t128749),(8,t128750)])
theorem t91339_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,10,7,0,2,6] [] [] t91339 = true := by
  dsimp only [t91339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128747_ok,t128748_ok,t128749_ok,t128750_ok]
  decide +kernel
def t91338 : CertTree := (.branch false t128743 [(2,t128744),(6,t128745),(8,t128746)])
theorem t91338_ok : checkTreeNode 12 85 11 [1,4,0,10,3,9,0,7,0,2,6] [] [] t91338 = true := by
  dsimp only [t91338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128743_ok,t128744_ok,t128745_ok,t128746_ok]
  decide +kernel
def t91337 : CertTree := (.branch false t128739 [(3,t128740),(6,t128741),(8,t128742)])
theorem t91337_ok : checkTreeNode 12 85 11 [1,4,10,0,3,9,0,7,0,2,6] [] [] t91337 = true := by
  dsimp only [t91337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128739_ok,t128740_ok,t128741_ok,t128742_ok]
  decide +kernel
def t91336 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91336_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,0,7,0,2,6] [10] [] t91336 = true := by
  decide +kernel
def t91335 : CertTree := (.conflictDup 3 5 8 10)
theorem t91335_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,0,7,10,2,6] [] [] t91335 = true := by
  decide +kernel
def t91334 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91334_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,10,7,0,2,6] [] [] t91334 = true := by
  decide +kernel
def t91333 : CertTree := (.branch false t128735 [(2,t128736),(6,t128737),(8,t128738)])
theorem t91333_ok : checkTreeNode 12 85 11 [1,4,0,9,3,10,0,7,0,2,6] [] [] t91333 = true := by
  dsimp only [t91333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128735_ok,t128736_ok,t128737_ok,t128738_ok]
  decide +kernel
def t91332 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t91332_ok : checkTreeNode 12 85 11 [1,4,10,9,3,0,0,7,0,2,6] [] [] t91332 = true := by
  decide +kernel
def t91331 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t91331_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,0,7,0,2,6] [10] [] t91331 = true := by
  decide +kernel
def t91330 : CertTree := (.dual 9 [(1,p 0x1344731468a41842082102),(1,p 0x113c63142908)] [])
theorem t91330_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,0,7,10,2,6] [] [] t91330 = true := by
  decide +kernel
def t91329 : CertTree := (.branch false t128731 [(3,t128732),(5,t128733),(8,t128734)])
theorem t91329_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,10,7,0,2,6] [] [] t91329 = true := by
  dsimp only [t91329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128731_ok,t128732_ok,t128733_ok,t128734_ok]
  decide +kernel
def t91328 : CertTree := (.conflictDup 1 3 4 6)
theorem t91328_ok : checkTreeNode 12 85 11 [1,4,9,0,3,10,0,7,0,2,6] [] [] t91328 = true := by
  decide +kernel
def t91327 : CertTree := (.conflictDup 1 3 3 5)
theorem t91327_ok : checkTreeNode 12 85 11 [1,4,9,10,3,0,0,7,0,2,6] [] [] t91327 = true := by
  decide +kernel
def t91326 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91326_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,0,7,0,2,6] [10] [] t91326 = true := by
  decide +kernel
def t91325 : CertTree := (.conflictDup 6 8 8 11)
theorem t91325_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,10,9,2,6] [] [] t91325 = true := by
  decide +kernel
def t91324 : CertTree := (.conflictDup 5 7 8 11)
theorem t91324_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,7,0,9,2,6] [] [] t91324 = true := by
  decide +kernel
def t91323 : CertTree := (.advance 8 10 t128730)
theorem t91323_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,7,0,9,2,6] [] [] t91323 = true := by
  dsimp only [t91323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128730_ok]
  decide +kernel
def t91322 : CertTree := (.dual 2 [(1,p 0x22420e3463142908)] [])
theorem t91322_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,7,0,9,2,6] [] [] t91322 = true := by
  decide +kernel
def t91321 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t91321_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,0,9,2,6] [10] [] t91321 = true := by
  decide +kernel
def t91320 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t91320_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,9,10,2,6] [] [] t91320 = true := by
  decide +kernel
def t91319 : CertTree := (.branch false t128726 [(2,t128727),(3,t128728),(8,t128729)])
theorem t91319_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,7,9,0,2,6] [] [] t91319 = true := by
  dsimp only [t91319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128726_ok,t128727_ok,t128728_ok,t128729_ok]
  decide +kernel
def t91318 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91318_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,7,9,0,2,6] [] [] t91318 = true := by
  decide +kernel
def t91317 : CertTree := (.branch false t128722 [(3,t128723),(5,t128724),(8,t128725)])
theorem t91317_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,7,9,0,2,6] [] [] t91317 = true := by
  dsimp only [t91317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128722_ok,t128723_ok,t128724_ok,t128725_ok]
  decide +kernel
def t91316 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91316_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,7,9,0,2,6] [10] [] t91316 = true := by
  decide +kernel
def t91315 : CertTree := (.conflictDup 4 6 8 10)
theorem t91315_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,7,0,10,2,6] [] [] t91315 = true := by
  decide +kernel
def t91314 : CertTree := (.branch false t128718 [(2,t128719),(3,t128720),(8,t128721)])
theorem t91314_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,7,10,0,2,6] [] [] t91314 = true := by
  dsimp only [t91314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128718_ok,t128719_ok,t128720_ok,t128721_ok]
  decide +kernel
def t91313 : CertTree := (.branch false t128714 [(2,t128715),(7,t128716),(8,t128717)])
theorem t91313_ok : checkTreeNode 12 85 11 [1,4,0,10,3,9,7,0,0,2,6] [] [] t91313 = true := by
  dsimp only [t91313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128714_ok,t128715_ok,t128716_ok,t128717_ok]
  decide +kernel
def t91312 : CertTree := (.dual 5 [(1,p 0x5d12107162106),(1,p 0x1544841c2908)] [])
theorem t91312_ok : checkTreeNode 12 85 11 [1,4,10,0,3,9,7,0,0,2,6] [] [] t91312 = true := by
  decide +kernel
def t91311 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t91311_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,7,0,0,2,6] [10] [] t91311 = true := by
  decide +kernel
def t91310 : CertTree := (.conflictDup 3 5 8 10)
theorem t91310_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,7,0,10,2,6] [] [] t91310 = true := by
  decide +kernel
def t91309 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91309_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,7,10,0,2,6] [] [] t91309 = true := by
  decide +kernel
def t91308 : CertTree := (.branch false t128710 [(2,t128711),(7,t128712),(8,t128713)])
theorem t91308_ok : checkTreeNode 12 85 11 [1,4,0,9,3,10,7,0,0,2,6] [] [] t91308 = true := by
  dsimp only [t91308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128710_ok,t128711_ok,t128712_ok,t128713_ok]
  decide +kernel
def t91307 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t91307_ok : checkTreeNode 12 85 11 [1,4,10,9,3,0,7,0,0,2,6] [] [] t91307 = true := by
  decide +kernel
def t91306 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91306_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,7,0,0,2,6] [10] [] t91306 = true := by
  decide +kernel
def t91305 : CertTree := (.dual 2 [(1,p 0x22420e3463142908)] [])
theorem t91305_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,7,0,10,2,6] [] [] t91305 = true := by
  decide +kernel
def t91304 : CertTree := (.branch false t128706 [(3,t128707),(5,t128708),(8,t128709)])
theorem t91304_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,7,10,0,2,6] [] [] t91304 = true := by
  dsimp only [t91304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128706_ok,t128707_ok,t128708_ok,t128709_ok]
  decide +kernel
def t91303 : CertTree := (.conflictDup 1 3 4 6)
theorem t91303_ok : checkTreeNode 12 85 11 [1,4,9,0,3,10,7,0,0,2,6] [] [] t91303 = true := by
  decide +kernel
def t91302 : CertTree := (.conflictDup 1 3 3 5)
theorem t91302_ok : checkTreeNode 12 85 11 [1,4,9,10,3,0,7,0,0,2,6] [] [] t91302 = true := by
  decide +kernel
def t91301 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91301_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,7,0,0,2,6] [10] [] t91301 = true := by
  decide +kernel
def t91300 : CertTree := (.branch false t128701 [(2,t128702),(3,t128703),(6,t128704),(8,t128705)])
theorem t91300_ok : checkTreeNode 12 85 11 [1,4,0,0,3,7,0,9,0,2,6] [] [] t91300 = true := by
  dsimp only [t91300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128701_ok,t128702_ok,t128703_ok,t128704_ok,t128705_ok]
  decide +kernel
def t91299 : CertTree := (.branch false t128696 [(2,t128697),(3,t128698),(7,t128699),(8,t128700)])
theorem t91299_ok : checkTreeNode 12 85 11 [1,4,0,0,3,7,9,0,0,2,6] [] [] t91299 = true := by
  dsimp only [t91299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128696_ok,t128697_ok,t128698_ok,t128699_ok,t128700_ok]
  decide +kernel
def t54976 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t54976_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,7,9,2,6] [] [] t54976 = true := by
  decide +kernel
def t54975 : CertTree := (.branch false t91341 [(2,t91342),(3,t91343),(5,t91344),(8,t91345)])
theorem t54975_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,9,7,0,2,6] [] [] t54975 = true := by
  dsimp only [t54975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91341_ok,t91342_ok,t91343_ok,t91344_ok,t91345_ok]
  decide +kernel
def t54974 : CertTree := (.branch false t91336 [(2,t91337),(3,t91338),(6,t91339),(8,t91340)])
theorem t54974_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,0,7,0,2,6] [] [] t54974 = true := by
  dsimp only [t54974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91336_ok,t91337_ok,t91338_ok,t91339_ok,t91340_ok]
  decide +kernel
def t54973 : CertTree := (.branch false t91331 [(2,t91332),(5,t91333),(6,t91334),(8,t91335)])
theorem t54973_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,0,7,0,2,6] [] [] t54973 = true := by
  dsimp only [t54973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91331_ok,t91332_ok,t91333_ok,t91334_ok,t91335_ok]
  decide +kernel
def t54972 : CertTree := (.branch false t91326 [(3,t91327),(5,t91328),(6,t91329),(8,t91330)])
theorem t54972_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,0,7,0,2,6] [] [] t54972 = true := by
  dsimp only [t54972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91326_ok,t91327_ok,t91328_ok,t91329_ok,t91330_ok]
  decide +kernel
def t54971 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t54971_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,7,0,2,6] [9] [] t54971 = true := by
  decide +kernel
def t54970 : CertTree := (.branch false t91321 [(2,t91322),(3,t91323),(5,t91324),(7,t91325)])
theorem t54970_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,0,9,2,6] [] [] t54970 = true := by
  dsimp only [t54970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91321_ok,t91322_ok,t91323_ok,t91324_ok,t91325_ok]
  decide +kernel
def t54969 : CertTree := (.branch false t91316 [(2,t91317),(3,t91318),(5,t91319),(8,t91320)])
theorem t54969_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,9,0,2,6] [] [] t54969 = true := by
  dsimp only [t54969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91316_ok,t91317_ok,t91318_ok,t91319_ok,t91320_ok]
  decide +kernel
def t54968 : CertTree := (.branch false t91311 [(2,t91312),(3,t91313),(7,t91314),(8,t91315)])
theorem t54968_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,7,0,0,2,6] [] [] t54968 = true := by
  dsimp only [t54968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91311_ok,t91312_ok,t91313_ok,t91314_ok,t91315_ok]
  decide +kernel
def t54967 : CertTree := (.branch false t91306 [(2,t91307),(5,t91308),(7,t91309),(8,t91310)])
theorem t54967_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,7,0,0,2,6] [] [] t54967 = true := by
  dsimp only [t54967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91306_ok,t91307_ok,t91308_ok,t91309_ok,t91310_ok]
  decide +kernel
def t54966 : CertTree := (.branch false t91301 [(3,t91302),(5,t91303),(7,t91304),(8,t91305)])
theorem t54966_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,7,0,0,2,6] [] [] t54966 = true := by
  dsimp only [t54966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91301_ok,t91302_ok,t91303_ok,t91304_ok,t91305_ok]
  decide +kernel
def t54965 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54965_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,7,0,0,2,6] [9] [] t54965 = true := by
  decide +kernel
def t54964 : CertTree := (.dual 4 [(1,p 0x88e738b1c318818c2),(1,p 0x111ce71218c6),(1,p 0x44739c2108),(1,p 0x2239ce)] [])
theorem t54964_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,0,9,2,6] [] [] t54964 = true := by
  decide +kernel
def t54963 : CertTree := (.advance 4 6 t91300)
theorem t54963_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,9,0,2,6] [] [] t54963 = true := by
  dsimp only [t54963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91300_ok]
  decide +kernel
def t54962 : CertTree := (.advance 4 6 t91299)
theorem t54962_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,9,0,0,2,6] [] [] t54962 = true := by
  dsimp only [t54962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91299_ok]
  decide +kernel
def t54961 : CertTree := (.dual 16 [(1,p 0xbaea90730839439c834618830c2),(4,p 0x1544739c18c6),(3,p 0x2239ce)] [])
theorem t54961_ok : checkTreeNode 12 85 10 [1,4,0,9,3,7,0,0,0,2,6] [] [] t54961 = true := by
  decide +kernel
def t54960 : CertTree := (.dual 5 [(1,p 0x5d14473982908),(1,p 0x1544739c2908),(1,p 0x44739c2108)] [])
theorem t54960_ok : checkTreeNode 12 85 10 [1,4,9,0,3,7,0,0,0,2,6] [] [] t54960 = true := by
  decide +kernel
def t54959 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t54959_ok : checkTreeNode 12 85 10 [1,4,0,0,3,7,0,0,0,2,6] [9] [] t54959 = true := by
  decide +kernel
def t29337 : CertTree := (.branch false t54971 [(2,t54972),(3,t54973),(5,t54974),(6,t54975),(8,t54976)])
theorem t29337_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,7,0,2,6] [] [] t29337 = true := by
  dsimp only [t29337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54971_ok,t54972_ok,t54973_ok,t54974_ok,t54975_ok,t54976_ok]
  decide +kernel
def t29336 : CertTree := (.branch false t54965 [(2,t54966),(3,t54967),(5,t54968),(7,t54969),(8,t54970)])
theorem t29336_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,7,0,0,2,6] [] [] t29336 = true := by
  dsimp only [t29336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54965_ok,t54966_ok,t54967_ok,t54968_ok,t54969_ok,t54970_ok]
  decide +kernel
def t29335 : CertTree := (.branch false t54959 [(2,t54960),(3,t54961),(6,t54962),(7,t54963),(8,t54964)])
theorem t29335_ok : checkTreeNode 12 85 9 [1,4,0,0,3,7,0,0,0,2,6] [] [] t29335 = true := by
  dsimp only [t29335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54959_ok,t54960_ok,t54961_ok,t54962_ok,t54963_ok,t54964_ok]
  decide +kernel
def t14920 : CertTree := (.dual 10000 [(3333,p 0x99e68c628b1c318818c2),(3334,p 0x113c63182108),(3333,p 0x39ce)] [])
theorem t14920_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,0,7,2,6] [] [] t14920 = true := by
  decide +kernel
def t14919 : CertTree := (.advance 9 11 t29337)
theorem t14919_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,7,0,2,6] [] [] t14919 = true := by
  dsimp only [t14919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29337_ok]
  decide +kernel
def t14918 : CertTree := (.advance 9 11 t29336)
theorem t14918_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,7,0,0,2,6] [] [] t14918 = true := by
  dsimp only [t14918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29336_ok]
  decide +kernel
def t14917 : CertTree := (.advance 9 11 t29335)
theorem t14917_ok : checkTreeNode 12 85 8 [1,4,0,0,3,7,0,0,0,2,6] [] [] t14917 = true := by
  dsimp only [t14917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29335_ok]
  decide +kernel
def t14916 : CertTree := (.dual 20 [(2,p 0x175d5448314398834518828c2),(1,p 0xaa279a318a),(1,p 0xaa239ce)] [])
theorem t14916_ok : checkTreeNode 12 85 8 [1,4,0,7,3,0,0,0,0,2,6] [] [] t14916 = true := by
  decide +kernel
def t14915 : CertTree := (.dual 2 [(1,p 0x154513463142908)] [])
theorem t14915_ok : checkTreeNode 12 85 8 [1,4,7,0,3,0,0,0,0,2,6] [] [] t14915 = true := by
  decide +kernel
def t14914 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t14914_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,0,0,2,6] [7] [] t14914 = true := by
  decide +kernel
def t7018 : CertTree := (.dual 10000 [(196,p 0xb96b5175d520e61e78c41862083102),(588,p 0xb96b5175d120e61e68841842082102),(196,p 0xb96b51755120e61a48841842082102),(785,p 0xb96b5154511ce61a2108),(392,p 0x2e5ad45511ce71a2108),(784,p 0x2e5ad45511ce7162108),(1177,p 0xb96b5111ce7162108)] [])
theorem t7018_ok : checkTreeNode 12 85 7 [1,4,6,0,0,3,0,0,0,2,0] [] [] t7018 = true := by
  decide +kernel
def t7017 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t7017_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,0,0,2,0] [6] [] t7017 = true := by
  decide +kernel
def t6977 : CertTree := (.branch false t14914 [(2,t14915),(3,t14916),(5,t14917),(6,t14918),(7,t14919),(8,t14920)])
theorem t6977_ok : checkTreeNode 12 85 7 [1,4,0,0,3,0,0,0,0,2,6] [] [] t6977 = true := by
  dsimp only [t6977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14914_ok,t14915_ok,t14916_ok,t14917_ok,t14918_ok,t14919_ok,t14920_ok]
  decide +kernel
end Pure12L85
