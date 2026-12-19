import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201821 : CertTree := (.conflictDup 2 4 8 11)
theorem t201821_ok : checkTreeNode 12 85 15 [1,2,14,6,7,8,10,12,11,5,4] [] [] t201821 = true := by
  decide +kernel
def t201820 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201820_ok : checkTreeNode 12 85 15 [1,2,0,6,7,8,10,12,11,5,4] [14] [] t201820 = true := by
  decide +kernel
def t201813 : CertTree := (.conflictDup 1 4 8 11)
theorem t201813_ok : checkTreeNode 12 85 15 [1,2,13,9,8,11,7,5,14,6,4] [] [] t201813 = true := by
  decide +kernel
def t201812 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t201812_ok : checkTreeNode 12 85 15 [1,2,13,9,8,11,7,5,0,6,4] [14] [] t201812 = true := by
  decide +kernel
def t187231 : CertTree := (.conflictDup 0 3 8 10)
theorem t187231_ok : checkTreeNode 12 85 14 [1,2,13,6,8,10,7,12,11,5,4] [] [] t187231 = true := by
  decide +kernel
def t187230 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187230_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,7,12,11,5,4] [13] [] t187230 = true := by
  decide +kernel
def t187229 : CertTree := (.conflictDup 0 3 8 10)
theorem t187229_ok : checkTreeNode 12 85 14 [1,2,13,6,8,7,10,12,11,5,4] [] [] t187229 = true := by
  decide +kernel
def t187228 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187228_ok : checkTreeNode 12 85 14 [1,2,0,6,8,7,10,12,11,5,4] [13] [] t187228 = true := by
  decide +kernel
def t187227 : CertTree := (.branch false t201820 [(2,t201821)])
theorem t187227_ok : checkTreeNode 12 85 14 [1,2,0,6,7,8,10,12,11,5,4] [] [] t187227 = true := by
  dsimp only [t187227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201820_ok,t201821_ok]
  decide +kernel
def t187120 : CertTree := (.conflictDup 3 5 8 10)
theorem t187120_ok : checkTreeNode 12 85 14 [1,2,0,11,8,9,7,5,13,6,4] [] [] t187120 = true := by
  decide +kernel
def t187119 : CertTree := (.conflictDup 0 3 5 7)
theorem t187119_ok : checkTreeNode 12 85 14 [1,2,13,11,8,9,7,5,0,6,4] [] [] t187119 = true := by
  decide +kernel
def t187118 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187118_ok : checkTreeNode 12 85 14 [1,2,0,11,8,9,7,5,0,6,4] [13] [] t187118 = true := by
  decide +kernel
def t187117 : CertTree := (.conflictDup 5 8 8 11)
theorem t187117_ok : checkTreeNode 12 85 14 [1,2,0,9,8,11,7,5,13,6,4] [] [] t187117 = true := by
  decide +kernel
def t187116 : CertTree := (.branch false t201812 [(8,t201813)])
theorem t187116_ok : checkTreeNode 12 85 14 [1,2,13,9,8,11,7,5,0,6,4] [] [] t187116 = true := by
  dsimp only [t187116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201812_ok,t201813_ok]
  decide +kernel
def t187115 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187115_ok : checkTreeNode 12 85 14 [1,2,0,9,8,11,7,5,0,6,4] [13] [] t187115 = true := by
  decide +kernel
def t187114 : CertTree := (.conflictDup 3 5 8 10)
theorem t187114_ok : checkTreeNode 12 85 14 [1,2,0,8,11,9,7,5,13,6,4] [] [] t187114 = true := by
  decide +kernel
def t187113 : CertTree := (.conflictDup 2 4 5 8)
theorem t187113_ok : checkTreeNode 12 85 14 [1,2,13,8,11,9,7,5,0,6,4] [] [] t187113 = true := by
  decide +kernel
def t187112 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187112_ok : checkTreeNode 12 85 14 [1,2,0,8,11,9,7,5,0,6,4] [13] [] t187112 = true := by
  decide +kernel
def t187111 : CertTree := (.conflictDup 5 8 8 11)
theorem t187111_ok : checkTreeNode 12 85 14 [1,2,0,8,9,11,7,5,13,6,4] [] [] t187111 = true := by
  decide +kernel
def t187110 : CertTree := (.conflictDup 1 4 5 8)
theorem t187110_ok : checkTreeNode 12 85 14 [1,2,13,8,9,11,7,5,0,6,4] [] [] t187110 = true := by
  decide +kernel
def t187109 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187109_ok : checkTreeNode 12 85 14 [1,2,0,8,9,11,7,5,0,6,4] [13] [] t187109 = true := by
  decide +kernel
def t159377 : CertTree := (.conflictDup 3 6 7 11)
theorem t159377_ok : checkTreeNode 12 85 13 [1,2,0,6,10,12,7,11,8,5,4] [] [] t159377 = true := by
  decide +kernel
def t159376 : CertTree := (.conflictDup 2 5 7 11)
theorem t159376_ok : checkTreeNode 12 85 13 [1,2,12,6,10,0,7,11,8,5,4] [] [] t159376 = true := by
  decide +kernel
def t159375 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159375_ok : checkTreeNode 12 85 13 [1,2,0,6,10,0,7,11,8,5,4] [12] [] t159375 = true := by
  decide +kernel
def t159374 : CertTree := (.conflictDup 3 6 6 9)
theorem t159374_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,7,12,8,5,4] [] [] t159374 = true := by
  decide +kernel
def t159373 : CertTree := (.conflictDup 2 4 5 7)
theorem t159373_ok : checkTreeNode 12 85 13 [1,2,12,6,10,11,7,0,8,5,4] [] [] t159373 = true := by
  decide +kernel
def t159372 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159372_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,7,0,8,5,4] [12] [] t159372 = true := by
  decide +kernel
def t159371 : CertTree := (.conflictDup 3 6 7 11)
theorem t159371_ok : checkTreeNode 12 85 13 [1,2,0,6,12,10,7,8,11,5,4] [] [] t159371 = true := by
  decide +kernel
def t159370 : CertTree := (.conflictDup 1 4 8 11)
theorem t159370_ok : checkTreeNode 12 85 13 [1,2,12,6,0,10,7,8,11,5,4] [] [] t159370 = true := by
  decide +kernel
def t159369 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159369_ok : checkTreeNode 12 85 13 [1,2,0,6,0,10,7,8,11,5,4] [12] [] t159369 = true := by
  decide +kernel
def t159368 : CertTree := (.conflictDup 4 6 8 11)
theorem t159368_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,7,8,12,5,4] [] [] t159368 = true := by
  decide +kernel
def t159367 : CertTree := (.conflictDup 0 3 6 8)
theorem t159367_ok : checkTreeNode 12 85 13 [1,2,12,6,10,11,7,8,0,5,4] [] [] t159367 = true := by
  decide +kernel
def t159366 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159366_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,7,8,0,5,4] [12] [] t159366 = true := by
  decide +kernel
def t159365 : CertTree := (.conflictDup 4 6 8 11)
theorem t159365_ok : checkTreeNode 12 85 13 [1,2,0,6,12,8,7,10,11,5,4] [] [] t159365 = true := by
  decide +kernel
def t159364 : CertTree := (.conflictDup 1 4 8 11)
theorem t159364_ok : checkTreeNode 12 85 13 [1,2,12,6,0,8,7,10,11,5,4] [] [] t159364 = true := by
  decide +kernel
def t159363 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159363_ok : checkTreeNode 12 85 13 [1,2,0,6,0,8,7,10,11,5,4] [12] [] t159363 = true := by
  decide +kernel
def t159362 : CertTree := (.conflictDup 5 7 8 11)
theorem t159362_ok : checkTreeNode 12 85 13 [1,2,0,6,8,12,7,11,10,5,4] [] [] t159362 = true := by
  decide +kernel
def t159361 : CertTree := (.conflictDup 0 3 8 10)
theorem t159361_ok : checkTreeNode 12 85 13 [1,2,12,6,8,0,7,11,10,5,4] [] [] t159361 = true := by
  decide +kernel
def t159360 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159360_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,7,11,10,5,4] [12] [] t159360 = true := by
  decide +kernel
def t159359 : CertTree := (.conflictDup 4 6 8 11)
theorem t159359_ok : checkTreeNode 12 85 13 [1,2,0,6,8,12,7,10,11,5,4] [] [] t159359 = true := by
  decide +kernel
def t159358 : CertTree := (.conflictDup 1 4 8 11)
theorem t159358_ok : checkTreeNode 12 85 13 [1,2,12,6,8,0,7,10,11,5,4] [] [] t159358 = true := by
  decide +kernel
def t159357 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159357_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,7,10,11,5,4] [12] [] t159357 = true := by
  decide +kernel
def t159356 : CertTree := (.conflictDup 6 8 8 10)
theorem t159356_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,7,10,12,5,4] [] [] t159356 = true := by
  decide +kernel
def t159355 : CertTree := (.conflictDup 1 5 5 8)
theorem t159355_ok : checkTreeNode 12 85 13 [1,2,12,6,8,11,7,10,0,5,4] [] [] t159355 = true := by
  decide +kernel
def t159354 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159354_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,7,10,0,5,4] [12] [] t159354 = true := by
  decide +kernel
def t159353 : CertTree := (.branch false t187230 [(2,t187231)])
theorem t159353_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,7,12,11,5,4] [] [] t159353 = true := by
  dsimp only [t159353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187230_ok,t187231_ok]
  decide +kernel
def t159352 : CertTree := (.conflictDup 1 4 8 11)
theorem t159352_ok : checkTreeNode 12 85 13 [1,2,12,6,8,10,7,0,11,5,4] [] [] t159352 = true := by
  decide +kernel
def t159351 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159351_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,7,0,11,5,4] [12] [] t159351 = true := by
  decide +kernel
def t159350 : CertTree := (.conflictDup 4 6 7 9)
theorem t159350_ok : checkTreeNode 12 85 13 [1,2,0,6,12,7,10,8,11,5,4] [] [] t159350 = true := by
  decide +kernel
def t159349 : CertTree := (.conflictDup 1 4 8 11)
theorem t159349_ok : checkTreeNode 12 85 13 [1,2,12,6,0,7,10,8,11,5,4] [] [] t159349 = true := by
  decide +kernel
def t159348 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159348_ok : checkTreeNode 12 85 13 [1,2,0,6,0,7,10,8,11,5,4] [12] [] t159348 = true := by
  decide +kernel
def t159347 : CertTree := (.conflictDup 4 6 8 10)
theorem t159347_ok : checkTreeNode 12 85 13 [1,2,0,6,10,7,11,8,12,5,4] [] [] t159347 = true := by
  decide +kernel
def t159346 : CertTree := (.conflictDup 2 4 5 7)
theorem t159346_ok : checkTreeNode 12 85 13 [1,2,12,6,10,7,11,8,0,5,4] [] [] t159346 = true := by
  decide +kernel
def t159345 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159345_ok : checkTreeNode 12 85 13 [1,2,0,6,10,7,11,8,0,5,4] [12] [] t159345 = true := by
  decide +kernel
def t159344 : CertTree := (.conflictDup 3 5 6 8)
theorem t159344_ok : checkTreeNode 12 85 13 [1,2,0,6,12,7,8,10,11,5,4] [] [] t159344 = true := by
  decide +kernel
def t159343 : CertTree := (.conflictDup 1 4 8 11)
theorem t159343_ok : checkTreeNode 12 85 13 [1,2,12,6,0,7,8,10,11,5,4] [] [] t159343 = true := by
  decide +kernel
def t159342 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159342_ok : checkTreeNode 12 85 13 [1,2,0,6,0,7,8,10,11,5,4] [12] [] t159342 = true := by
  decide +kernel
def t159341 : CertTree := (.conflictDup 4 6 8 10)
theorem t159341_ok : checkTreeNode 12 85 13 [1,2,0,6,10,7,8,11,12,5,4] [] [] t159341 = true := by
  decide +kernel
def t159340 : CertTree := (.conflictDup 0 3 5 7)
theorem t159340_ok : checkTreeNode 12 85 13 [1,2,12,6,10,7,8,11,0,5,4] [] [] t159340 = true := by
  decide +kernel
def t159339 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159339_ok : checkTreeNode 12 85 13 [1,2,0,6,10,7,8,11,0,5,4] [12] [] t159339 = true := by
  decide +kernel
def t159338 : CertTree := (.branch false t187228 [(2,t187229)])
theorem t159338_ok : checkTreeNode 12 85 13 [1,2,0,6,8,7,10,12,11,5,4] [] [] t159338 = true := by
  dsimp only [t159338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187228_ok,t187229_ok]
  decide +kernel
def t159337 : CertTree := (.conflictDup 1 4 8 11)
theorem t159337_ok : checkTreeNode 12 85 13 [1,2,12,6,8,7,10,0,11,5,4] [] [] t159337 = true := by
  decide +kernel
def t159336 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159336_ok : checkTreeNode 12 85 13 [1,2,0,6,8,7,10,0,11,5,4] [12] [] t159336 = true := by
  decide +kernel
def t159335 : CertTree := (.conflictDup 4 6 7 9)
theorem t159335_ok : checkTreeNode 12 85 13 [1,2,0,6,7,12,10,8,11,5,4] [] [] t159335 = true := by
  decide +kernel
def t159334 : CertTree := (.conflictDup 1 4 8 11)
theorem t159334_ok : checkTreeNode 12 85 13 [1,2,12,6,7,0,10,8,11,5,4] [] [] t159334 = true := by
  decide +kernel
def t159333 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159333_ok : checkTreeNode 12 85 13 [1,2,0,6,7,0,10,8,11,5,4] [12] [] t159333 = true := by
  decide +kernel
def t159332 : CertTree := (.conflictDup 6 8 8 11)
theorem t159332_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,12,8,11,5,4] [] [] t159332 = true := by
  decide +kernel
def t159331 : CertTree := (.conflictDup 1 4 8 11)
theorem t159331_ok : checkTreeNode 12 85 13 [1,2,12,6,7,10,0,8,11,5,4] [] [] t159331 = true := by
  decide +kernel
def t159330 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159330_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,0,8,11,5,4] [12] [] t159330 = true := by
  decide +kernel
def t159329 : CertTree := (.conflictDup 5 7 8 11)
theorem t159329_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,11,8,12,5,4] [] [] t159329 = true := by
  decide +kernel
def t159328 : CertTree := (.conflictDup 0 4 5 7)
theorem t159328_ok : checkTreeNode 12 85 13 [1,2,12,6,7,10,11,8,0,5,4] [] [] t159328 = true := by
  decide +kernel
def t159327 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159327_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,11,8,0,5,4] [12] [] t159327 = true := by
  decide +kernel
def t159326 : CertTree := (.conflictDup 5 7 8 11)
theorem t159326_ok : checkTreeNode 12 85 13 [1,2,0,6,7,12,8,10,11,5,4] [] [] t159326 = true := by
  decide +kernel
def t159325 : CertTree := (.conflictDup 1 4 8 11)
theorem t159325_ok : checkTreeNode 12 85 13 [1,2,12,6,7,0,8,10,11,5,4] [] [] t159325 = true := by
  decide +kernel
def t159324 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159324_ok : checkTreeNode 12 85 13 [1,2,0,6,7,0,8,10,11,5,4] [12] [] t159324 = true := by
  decide +kernel
def t159323 : CertTree := (.conflictDup 6 8 8 11)
theorem t159323_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,8,12,11,5,4] [] [] t159323 = true := by
  decide +kernel
def t159322 : CertTree := (.conflictDup 1 4 8 11)
theorem t159322_ok : checkTreeNode 12 85 13 [1,2,12,6,7,10,8,0,11,5,4] [] [] t159322 = true := by
  decide +kernel
def t159321 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159321_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,8,0,11,5,4] [12] [] t159321 = true := by
  decide +kernel
def t159320 : CertTree := (.conflictDup 4 6 8 10)
theorem t159320_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,8,11,12,5,4] [] [] t159320 = true := by
  decide +kernel
def t159319 : CertTree := (.conflictDup 2 4 5 7)
theorem t159319_ok : checkTreeNode 12 85 13 [1,2,12,6,7,10,8,11,0,5,4] [] [] t159319 = true := by
  decide +kernel
def t159318 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159318_ok : checkTreeNode 12 85 13 [1,2,0,6,7,10,8,11,0,5,4] [12] [] t159318 = true := by
  decide +kernel
def t159317 : CertTree := (.advance 3 5 t187227)
theorem t159317_ok : checkTreeNode 12 85 13 [1,2,0,6,7,8,10,12,11,5,4] [] [] t159317 = true := by
  dsimp only [t159317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187227_ok]
  decide +kernel
def t159316 : CertTree := (.conflictDup 1 4 8 11)
theorem t159316_ok : checkTreeNode 12 85 13 [1,2,12,6,7,8,10,0,11,5,4] [] [] t159316 = true := by
  decide +kernel
def t159315 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159315_ok : checkTreeNode 12 85 13 [1,2,0,6,7,8,10,0,11,5,4] [12] [] t159315 = true := by
  decide +kernel
def t159205 : CertTree := (.branch false t187118 [(2,t187119),(8,t187120)])
theorem t159205_ok : checkTreeNode 12 85 13 [1,2,0,11,8,9,7,5,0,6,4] [] [] t159205 = true := by
  dsimp only [t159205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187118_ok,t187119_ok,t187120_ok]
  decide +kernel
def t159204 : CertTree := (.branch false t187115 [(2,t187116),(8,t187117)])
theorem t159204_ok : checkTreeNode 12 85 13 [1,2,0,9,8,11,7,5,0,6,4] [] [] t159204 = true := by
  dsimp only [t159204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187115_ok,t187116_ok,t187117_ok]
  decide +kernel
def t159203 : CertTree := (.branch false t187112 [(2,t187113),(8,t187114)])
theorem t159203_ok : checkTreeNode 12 85 13 [1,2,0,8,11,9,7,5,0,6,4] [] [] t159203 = true := by
  dsimp only [t159203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187112_ok,t187113_ok,t187114_ok]
  decide +kernel
def t159202 : CertTree := (.branch false t187109 [(2,t187110),(8,t187111)])
theorem t159202_ok : checkTreeNode 12 85 13 [1,2,0,8,9,11,7,5,0,6,4] [] [] t159202 = true := by
  dsimp only [t159202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187109_ok,t187110_ok,t187111_ok]
  decide +kernel
def t120430 : CertTree := (.branch false t159375 [(2,t159376),(5,t159377)])
theorem t120430_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,7,11,8,5,4] [] [] t120430 = true := by
  dsimp only [t120430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159375_ok,t159376_ok,t159377_ok]
  decide +kernel
def t120429 : CertTree := (.branch false t159372 [(2,t159373),(7,t159374)])
theorem t120429_ok : checkTreeNode 12 85 12 [1,2,0,6,10,11,7,0,8,5,4] [] [] t120429 = true := by
  dsimp only [t120429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159372_ok,t159373_ok,t159374_ok]
  decide +kernel
def t120428 : CertTree := (.conflictDup 2 4 8 11)
theorem t120428_ok : checkTreeNode 12 85 12 [1,2,11,6,10,0,7,0,8,5,4] [] [] t120428 = true := by
  decide +kernel
def t120427 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120427_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,7,0,8,5,4] [11] [] t120427 = true := by
  decide +kernel
def t120426 : CertTree := (.branch false t159369 [(2,t159370),(4,t159371)])
theorem t120426_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,7,8,11,5,4] [] [] t120426 = true := by
  dsimp only [t120426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159369_ok,t159370_ok,t159371_ok]
  decide +kernel
def t120425 : CertTree := (.conflictDup 3 5 5 7)
theorem t120425_ok : checkTreeNode 12 85 12 [1,2,0,6,11,10,7,8,0,5,4] [] [] t120425 = true := by
  decide +kernel
def t120424 : CertTree := (.conflictDup 2 4 5 7)
theorem t120424_ok : checkTreeNode 12 85 12 [1,2,11,6,0,10,7,8,0,5,4] [] [] t120424 = true := by
  decide +kernel
def t120423 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120423_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,7,8,0,5,4] [11] [] t120423 = true := by
  decide +kernel
def t120422 : CertTree := (.conflictDup 3 5 8 10)
theorem t120422_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,7,8,11,5,4] [] [] t120422 = true := by
  decide +kernel
def t120421 : CertTree := (.branch false t159366 [(2,t159367),(8,t159368)])
theorem t120421_ok : checkTreeNode 12 85 12 [1,2,0,6,10,11,7,8,0,5,4] [] [] t120421 = true := by
  dsimp only [t120421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159366_ok,t159367_ok,t159368_ok]
  decide +kernel
def t120420 : CertTree := (.dual 8 [(1,p 0x5cb4a04a4e4473143188),(1,p 0x94a4398c)] [])
theorem t120420_ok : checkTreeNode 12 85 12 [1,2,11,6,10,0,7,8,0,5,4] [] [] t120420 = true := by
  decide +kernel
def t120419 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120419_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,7,8,0,5,4] [11] [] t120419 = true := by
  decide +kernel
def t120418 : CertTree := (.branch false t159363 [(2,t159364),(4,t159365)])
theorem t120418_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,7,10,11,5,4] [] [] t120418 = true := by
  dsimp only [t120418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159363_ok,t159364_ok,t159365_ok]
  decide +kernel
def t120417 : CertTree := (.conflictDup 3 5 6 8)
theorem t120417_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,7,10,0,5,4] [] [] t120417 = true := by
  decide +kernel
def t120416 : CertTree := (.conflictDup 2 4 6 8)
theorem t120416_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,7,10,0,5,4] [] [] t120416 = true := by
  decide +kernel
def t120415 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120415_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,7,10,0,5,4] [11] [] t120415 = true := by
  decide +kernel
def t120414 : CertTree := (.conflictDup 3 5 8 10)
theorem t120414_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,7,0,11,5,4] [] [] t120414 = true := by
  decide +kernel
def t120413 : CertTree := (.conflictDup 4 6 6 8)
theorem t120413_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,7,11,0,5,4] [] [] t120413 = true := by
  decide +kernel
def t120412 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t120412_ok : checkTreeNode 12 85 12 [1,2,11,6,10,8,7,0,0,5,4] [] [] t120412 = true := by
  decide +kernel
def t120411 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120411_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,7,0,0,5,4] [11] [] t120411 = true := by
  decide +kernel
def t120410 : CertTree := (.branch false t159360 [(2,t159361),(5,t159362)])
theorem t120410_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,7,11,10,5,4] [] [] t120410 = true := by
  dsimp only [t120410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159360_ok,t159361_ok,t159362_ok]
  decide +kernel
def t120409 : CertTree := (.conflictDup 4 6 8 11)
theorem t120409_ok : checkTreeNode 12 85 12 [1,2,0,6,8,11,7,0,10,5,4] [] [] t120409 = true := by
  decide +kernel
def t120408 : CertTree := (.conflictDup 1 4 8 11)
theorem t120408_ok : checkTreeNode 12 85 12 [1,2,11,6,8,0,7,0,10,5,4] [] [] t120408 = true := by
  decide +kernel
def t120407 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120407_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,7,0,10,5,4] [11] [] t120407 = true := by
  decide +kernel
def t120406 : CertTree := (.branch false t159357 [(2,t159358),(5,t159359)])
theorem t120406_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,7,10,11,5,4] [] [] t120406 = true := by
  dsimp only [t120406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159357_ok,t159358_ok,t159359_ok]
  decide +kernel
def t120405 : CertTree := (.branch false t159354 [(2,t159355),(8,t159356)])
theorem t120405_ok : checkTreeNode 12 85 12 [1,2,0,6,8,11,7,10,0,5,4] [] [] t120405 = true := by
  dsimp only [t120405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159354_ok,t159355_ok,t159356_ok]
  decide +kernel
def t120404 : CertTree := (.conflictDup 2 4 6 8)
theorem t120404_ok : checkTreeNode 12 85 12 [1,2,11,6,8,0,7,10,0,5,4] [] [] t120404 = true := by
  decide +kernel
def t120403 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120403_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,7,10,0,5,4] [11] [] t120403 = true := by
  decide +kernel
def t120402 : CertTree := (.branch false t159351 [(2,t159352),(7,t159353)])
theorem t120402_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,7,0,11,5,4] [] [] t120402 = true := by
  dsimp only [t120402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159351_ok,t159352_ok,t159353_ok]
  decide +kernel
def t120401 : CertTree := (.conflictDup 4 6 6 8)
theorem t120401_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,7,11,0,5,4] [] [] t120401 = true := by
  decide +kernel
def t120400 : CertTree := (.conflictDup 2 4 5 7)
theorem t120400_ok : checkTreeNode 12 85 12 [1,2,11,6,8,10,7,0,0,5,4] [] [] t120400 = true := by
  decide +kernel
def t120399 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120399_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,7,0,0,5,4] [11] [] t120399 = true := by
  decide +kernel
def t120398 : CertTree := (.conflictDup 5 7 7 9)
theorem t120398_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,11,10,8,5,4] [] [] t120398 = true := by
  decide +kernel
def t120397 : CertTree := (.conflictDup 3 5 8 11)
theorem t120397_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,0,10,8,5,4] [] [] t120397 = true := by
  decide +kernel
def t120396 : CertTree := (.conflictDup 2 4 8 11)
theorem t120396_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,0,10,8,5,4] [] [] t120396 = true := by
  decide +kernel
def t120395 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120395_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,0,10,8,5,4] [11] [] t120395 = true := by
  decide +kernel
def t120394 : CertTree := (.conflictDup 6 8 8 11)
theorem t120394_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,11,8,10,5,4] [] [] t120394 = true := by
  decide +kernel
def t120393 : CertTree := (.conflictDup 4 6 7 9)
theorem t120393_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,0,8,10,5,4] [] [] t120393 = true := by
  decide +kernel
def t120392 : CertTree := (.conflictDup 1 4 8 11)
theorem t120392_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,0,8,10,5,4] [] [] t120392 = true := by
  decide +kernel
def t120391 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120391_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,0,8,10,5,4] [11] [] t120391 = true := by
  decide +kernel
def t120390 : CertTree := (.branch false t159348 [(2,t159349),(4,t159350)])
theorem t120390_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,10,8,11,5,4] [] [] t120390 = true := by
  dsimp only [t120390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159348_ok,t159349_ok,t159350_ok]
  decide +kernel
def t120389 : CertTree := (.conflictDup 4 6 6 8)
theorem t120389_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,10,8,0,5,4] [] [] t120389 = true := by
  decide +kernel
def t120388 : CertTree := (.conflictDup 2 4 5 7)
theorem t120388_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,10,8,0,5,4] [] [] t120388 = true := by
  decide +kernel
def t120387 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120387_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,10,8,0,5,4] [11] [] t120387 = true := by
  decide +kernel
def t120386 : CertTree := (.conflictDup 3 5 8 10)
theorem t120386_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,0,8,11,5,4] [] [] t120386 = true := by
  decide +kernel
def t120385 : CertTree := (.branch false t159345 [(2,t159346),(8,t159347)])
theorem t120385_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,11,8,0,5,4] [] [] t120385 = true := by
  dsimp only [t120385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159345_ok,t159346_ok,t159347_ok]
  decide +kernel
def t120384 : CertTree := (.conflictDup 2 4 4 6)
theorem t120384_ok : checkTreeNode 12 85 12 [1,2,11,6,10,7,0,8,0,5,4] [] [] t120384 = true := by
  decide +kernel
def t120383 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120383_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,0,8,0,5,4] [11] [] t120383 = true := by
  decide +kernel
def t120382 : CertTree := (.branch false t159342 [(2,t159343),(4,t159344)])
theorem t120382_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,8,10,11,5,4] [] [] t120382 = true := by
  dsimp only [t120382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159342_ok,t159343_ok,t159344_ok]
  decide +kernel
def t120381 : CertTree := (.conflictDup 4 6 6 8)
theorem t120381_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,8,10,0,5,4] [] [] t120381 = true := by
  decide +kernel
def t120380 : CertTree := (.dual 3 [(1,p 0x2d291a2948)] [])
theorem t120380_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,8,10,0,5,4] [] [] t120380 = true := by
  decide +kernel
def t120379 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120379_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,8,10,0,5,4] [11] [] t120379 = true := by
  decide +kernel
def t120378 : CertTree := (.conflictDup 3 5 8 10)
theorem t120378_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,0,11,5,4] [] [] t120378 = true := by
  decide +kernel
def t120377 : CertTree := (.branch false t159339 [(2,t159340),(8,t159341)])
theorem t120377_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,11,0,5,4] [] [] t120377 = true := by
  dsimp only [t120377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159339_ok,t159340_ok,t159341_ok]
  decide +kernel
def t120376 : CertTree := (.conflictDup 2 4 4 6)
theorem t120376_ok : checkTreeNode 12 85 12 [1,2,11,6,10,7,8,0,0,5,4] [] [] t120376 = true := by
  decide +kernel
def t120375 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120375_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,0,0,5,4] [11] [] t120375 = true := by
  decide +kernel
def t120374 : CertTree := (.conflictDup 3 6 7 9)
theorem t120374_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,0,10,11,5,4] [] [] t120374 = true := by
  decide +kernel
def t120373 : CertTree := (.conflictDup 3 6 6 8)
theorem t120373_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,11,10,0,5,4] [] [] t120373 = true := by
  decide +kernel
def t120372 : CertTree := (.conflictDup 0 3 3 5)
theorem t120372_ok : checkTreeNode 12 85 12 [1,2,11,6,8,7,0,10,0,5,4] [] [] t120372 = true := by
  decide +kernel
def t120371 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120371_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,0,10,0,5,4] [11] [] t120371 = true := by
  decide +kernel
def t120370 : CertTree := (.branch false t159336 [(2,t159337),(7,t159338)])
theorem t120370_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,10,0,11,5,4] [] [] t120370 = true := by
  dsimp only [t120370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159336_ok,t159337_ok,t159338_ok]
  decide +kernel
def t120369 : CertTree := (.conflictDup 3 6 6 8)
theorem t120369_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,10,11,0,5,4] [] [] t120369 = true := by
  decide +kernel
def t120368 : CertTree := (.conflictDup 2 4 5 7)
theorem t120368_ok : checkTreeNode 12 85 12 [1,2,11,6,8,7,10,0,0,5,4] [] [] t120368 = true := by
  decide +kernel
def t120367 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120367_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,10,0,0,5,4] [11] [] t120367 = true := by
  decide +kernel
def t120366 : CertTree := (.conflictDup 6 8 8 11)
theorem t120366_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,11,8,10,5,4] [] [] t120366 = true := by
  decide +kernel
def t120365 : CertTree := (.conflictDup 4 6 7 9)
theorem t120365_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,0,8,10,5,4] [] [] t120365 = true := by
  decide +kernel
def t120364 : CertTree := (.conflictDup 1 4 8 11)
theorem t120364_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,0,8,10,5,4] [] [] t120364 = true := by
  decide +kernel
def t120363 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120363_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,0,8,10,5,4] [11] [] t120363 = true := by
  decide +kernel
def t120362 : CertTree := (.branch false t159333 [(2,t159334),(5,t159335)])
theorem t120362_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,10,8,11,5,4] [] [] t120362 = true := by
  dsimp only [t120362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159333_ok,t159334_ok,t159335_ok]
  decide +kernel
def t120361 : CertTree := (.conflictDup 4 6 6 8)
theorem t120361_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,10,8,0,5,4] [] [] t120361 = true := by
  decide +kernel
def t120360 : CertTree := (.conflictDup 1 3 3 5)
theorem t120360_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,10,8,0,5,4] [] [] t120360 = true := by
  decide +kernel
def t120359 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120359_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,10,8,0,5,4] [11] [] t120359 = true := by
  decide +kernel
def t120358 : CertTree := (.branch false t159330 [(2,t159331),(6,t159332)])
theorem t120358_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,0,8,11,5,4] [] [] t120358 = true := by
  dsimp only [t120358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159330_ok,t159331_ok,t159332_ok]
  decide +kernel
def t120357 : CertTree := (.branch false t159327 [(2,t159328),(8,t159329)])
theorem t120357_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,11,8,0,5,4] [] [] t120357 = true := by
  dsimp only [t120357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159327_ok,t159328_ok,t159329_ok]
  decide +kernel
def t120356 : CertTree := (.conflictDup 2 4 4 6)
theorem t120356_ok : checkTreeNode 12 85 12 [1,2,11,6,7,10,0,8,0,5,4] [] [] t120356 = true := by
  decide +kernel
def t120355 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120355_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,0,8,0,5,4] [11] [] t120355 = true := by
  decide +kernel
def t120354 : CertTree := (.conflictDup 6 8 8 11)
theorem t120354_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,8,11,10,5,4] [] [] t120354 = true := by
  decide +kernel
def t120353 : CertTree := (.conflictDup 5 7 8 11)
theorem t120353_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,8,0,10,5,4] [] [] t120353 = true := by
  decide +kernel
def t120352 : CertTree := (.conflictDup 1 4 8 11)
theorem t120352_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,8,0,10,5,4] [] [] t120352 = true := by
  decide +kernel
def t120351 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120351_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,8,0,10,5,4] [11] [] t120351 = true := by
  decide +kernel
def t120350 : CertTree := (.branch false t159324 [(2,t159325),(5,t159326)])
theorem t120350_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,8,10,11,5,4] [] [] t120350 = true := by
  dsimp only [t120350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159324_ok,t159325_ok,t159326_ok]
  decide +kernel
def t120349 : CertTree := (.conflictDup 4 6 6 8)
theorem t120349_ok : checkTreeNode 12 85 12 [1,2,0,6,7,11,8,10,0,5,4] [] [] t120349 = true := by
  decide +kernel
def t120348 : CertTree := (.conflictDup 1 3 3 5)
theorem t120348_ok : checkTreeNode 12 85 12 [1,2,11,6,7,0,8,10,0,5,4] [] [] t120348 = true := by
  decide +kernel
def t120347 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120347_ok : checkTreeNode 12 85 12 [1,2,0,6,7,0,8,10,0,5,4] [11] [] t120347 = true := by
  decide +kernel
def t120346 : CertTree := (.branch false t159321 [(2,t159322),(7,t159323)])
theorem t120346_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,8,0,11,5,4] [] [] t120346 = true := by
  dsimp only [t120346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159321_ok,t159322_ok,t159323_ok]
  decide +kernel
def t120345 : CertTree := (.branch false t159318 [(2,t159319),(8,t159320)])
theorem t120345_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,8,11,0,5,4] [] [] t120345 = true := by
  dsimp only [t120345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159318_ok,t159319_ok,t159320_ok]
  decide +kernel
def t120344 : CertTree := (.conflictDup 2 4 4 6)
theorem t120344_ok : checkTreeNode 12 85 12 [1,2,11,6,7,10,8,0,0,5,4] [] [] t120344 = true := by
  decide +kernel
def t120343 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120343_ok : checkTreeNode 12 85 12 [1,2,0,6,7,10,8,0,0,5,4] [11] [] t120343 = true := by
  decide +kernel
def t120342 : CertTree := (.conflictDup 3 6 7 9)
theorem t120342_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,0,10,11,5,4] [] [] t120342 = true := by
  decide +kernel
def t120341 : CertTree := (.conflictDup 3 6 6 8)
theorem t120341_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,11,10,0,5,4] [] [] t120341 = true := by
  decide +kernel
def t120340 : CertTree := (.conflictDup 1 3 3 5)
theorem t120340_ok : checkTreeNode 12 85 12 [1,2,11,6,7,8,0,10,0,5,4] [] [] t120340 = true := by
  decide +kernel
def t120339 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120339_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,0,10,0,5,4] [11] [] t120339 = true := by
  decide +kernel
def t120338 : CertTree := (.branch false t159315 [(2,t159316),(7,t159317)])
theorem t120338_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,10,0,11,5,4] [] [] t120338 = true := by
  dsimp only [t120338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159315_ok,t159316_ok,t159317_ok]
  decide +kernel
def t120337 : CertTree := (.conflictDup 3 6 6 8)
theorem t120337_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,10,11,0,5,4] [] [] t120337 = true := by
  decide +kernel
def t120336 : CertTree := (.conflictDup 1 3 3 5)
theorem t120336_ok : checkTreeNode 12 85 12 [1,2,11,6,7,8,10,0,0,5,4] [] [] t120336 = true := by
  decide +kernel
def t120335 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120335_ok : checkTreeNode 12 85 12 [1,2,0,6,7,8,10,0,0,5,4] [11] [] t120335 = true := by
  decide +kernel
def t120274 : CertTree := (.conflictDup 4 6 8 10)
theorem t120274_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,7,5,11,6,4] [] [] t120274 = true := by
  decide +kernel
def t120273 : CertTree := (.conflictDup 3 5 5 8)
theorem t120273_ok : checkTreeNode 12 85 12 [1,2,0,11,9,8,7,5,0,6,4] [] [] t120273 = true := by
  decide +kernel
def t120272 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t120272_ok : checkTreeNode 12 85 12 [1,2,11,0,9,8,7,5,0,6,4] [] [] t120272 = true := by
  decide +kernel
def t120271 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120271_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,7,5,0,6,4] [11] [] t120271 = true := by
  decide +kernel
def t120270 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t120270_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,7,5,11,6,4] [] [] t120270 = true := by
  decide +kernel
def t120269 : CertTree := (.conflictDup 3 5 5 8)
theorem t120269_ok : checkTreeNode 12 85 12 [1,2,0,9,11,8,7,5,0,6,4] [] [] t120269 = true := by
  decide +kernel
def t120268 : CertTree := (.conflictDup 2 4 5 8)
theorem t120268_ok : checkTreeNode 12 85 12 [1,2,11,9,0,8,7,5,0,6,4] [] [] t120268 = true := by
  decide +kernel
def t120267 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120267_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,7,5,0,6,4] [11] [] t120267 = true := by
  decide +kernel
def t120266 : CertTree := (.conflictDup 5 8 8 11)
theorem t120266_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,7,5,11,6,4] [] [] t120266 = true := by
  decide +kernel
def t120265 : CertTree := (.advance 6 8 t159205)
theorem t120265_ok : checkTreeNode 12 85 12 [1,2,0,11,8,9,7,5,0,6,4] [] [] t120265 = true := by
  dsimp only [t120265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159205_ok]
  decide +kernel
def t120264 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t120264_ok : checkTreeNode 12 85 12 [1,2,11,0,8,9,7,5,0,6,4] [] [] t120264 = true := by
  decide +kernel
def t120263 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120263_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,7,5,0,6,4] [11] [] t120263 = true := by
  decide +kernel
def t120262 : CertTree := (.conflictDup 3 5 8 10)
theorem t120262_ok : checkTreeNode 12 85 12 [1,2,0,9,8,0,7,5,11,6,4] [] [] t120262 = true := by
  decide +kernel
def t120261 : CertTree := (.advance 6 8 t159204)
theorem t120261_ok : checkTreeNode 12 85 12 [1,2,0,9,8,11,7,5,0,6,4] [] [] t120261 = true := by
  dsimp only [t120261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159204_ok]
  decide +kernel
def t120260 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t120260_ok : checkTreeNode 12 85 12 [1,2,11,9,8,0,7,5,0,6,4] [] [] t120260 = true := by
  decide +kernel
def t120259 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120259_ok : checkTreeNode 12 85 12 [1,2,0,9,8,0,7,5,0,6,4] [11] [] t120259 = true := by
  decide +kernel
def t120258 : CertTree := (.conflictDup 5 8 8 11)
theorem t120258_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,7,5,11,6,4] [] [] t120258 = true := by
  decide +kernel
def t120257 : CertTree := (.advance 6 8 t159203)
theorem t120257_ok : checkTreeNode 12 85 12 [1,2,0,8,11,9,7,5,0,6,4] [] [] t120257 = true := by
  dsimp only [t120257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159203_ok]
  decide +kernel
def t120256 : CertTree := (.conflictDup 1 4 5 8)
theorem t120256_ok : checkTreeNode 12 85 12 [1,2,11,8,0,9,7,5,0,6,4] [] [] t120256 = true := by
  decide +kernel
def t120255 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120255_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,7,5,0,6,4] [11] [] t120255 = true := by
  decide +kernel
def t120254 : CertTree := (.conflictDup 3 5 8 10)
theorem t120254_ok : checkTreeNode 12 85 12 [1,2,0,8,9,0,7,5,11,6,4] [] [] t120254 = true := by
  decide +kernel
def t120253 : CertTree := (.advance 6 8 t159202)
theorem t120253_ok : checkTreeNode 12 85 12 [1,2,0,8,9,11,7,5,0,6,4] [] [] t120253 = true := by
  dsimp only [t120253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159202_ok]
  decide +kernel
def t120252 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t120252_ok : checkTreeNode 12 85 12 [1,2,11,8,9,0,7,5,0,6,4] [] [] t120252 = true := by
  decide +kernel
def t120251 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120251_ok : checkTreeNode 12 85 12 [1,2,0,8,9,0,7,5,0,6,4] [11] [] t120251 = true := by
  decide +kernel
def t83415 : CertTree := (.conflictDup 6 8 8 11)
theorem t83415_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,7,10,8,5,4] [] [] t83415 = true := by
  decide +kernel
def t83414 : CertTree := (.conflictDup 5 7 8 11)
theorem t83414_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,7,0,8,5,4] [] [] t83414 = true := by
  decide +kernel
def t83413 : CertTree := (.branch false t120427 [(2,t120428),(5,t120429),(7,t120430)])
theorem t83413_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,7,0,8,5,4] [] [] t83413 = true := by
  dsimp only [t83413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120427_ok,t120428_ok,t120429_ok,t120430_ok]
  decide +kernel
def t83412 : CertTree := (.conflictDup 0 3 8 10)
theorem t83412_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,7,0,8,5,4] [] [] t83412 = true := by
  decide +kernel
def t83411 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t83411_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,7,0,8,5,4] [10] [] t83411 = true := by
  decide +kernel
def t83410 : CertTree := (.conflictDup 6 8 8 10)
theorem t83410_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,7,8,10,5,4] [] [] t83410 = true := by
  decide +kernel
def t83409 : CertTree := (.branch false t120423 [(2,t120424),(4,t120425),(8,t120426)])
theorem t83409_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,7,8,0,5,4] [] [] t83409 = true := by
  dsimp only [t83409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120423_ok,t120424_ok,t120425_ok,t120426_ok]
  decide +kernel
def t83408 : CertTree := (.branch false t120419 [(2,t120420),(5,t120421),(8,t120422)])
theorem t83408_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,7,8,0,5,4] [] [] t83408 = true := by
  dsimp only [t83408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120419_ok,t120420_ok,t120421_ok,t120422_ok]
  decide +kernel
def t83407 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t83407_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,7,8,0,5,4] [] [] t83407 = true := by
  decide +kernel
def t83406 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t83406_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,7,8,0,5,4] [10] [] t83406 = true := by
  decide +kernel
def t83405 : CertTree := (.conflictDup 5 7 8 10)
theorem t83405_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,0,10,5,4] [] [] t83405 = true := by
  decide +kernel
def t83404 : CertTree := (.branch false t120415 [(2,t120416),(4,t120417),(8,t120418)])
theorem t83404_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,10,0,5,4] [] [] t83404 = true := by
  dsimp only [t83404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120415_ok,t120416_ok,t120417_ok,t120418_ok]
  decide +kernel
def t83403 : CertTree := (.branch false t120411 [(2,t120412),(7,t120413),(8,t120414)])
theorem t83403_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,7,0,0,5,4] [] [] t83403 = true := by
  dsimp only [t83403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120411_ok,t120412_ok,t120413_ok,t120414_ok]
  decide +kernel
def t83402 : CertTree := (.dual 10000 [(3333,p 0x548420314a),(3334,p 0x4c8420294a),(3333,p 0x4210)] [])
theorem t83402_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,7,0,0,5,4] [] [] t83402 = true := by
  decide +kernel
def t83401 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83401_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,0,0,5,4] [10] [] t83401 = true := by
  decide +kernel
def t83400 : CertTree := (.branch false t120407 [(2,t120408),(5,t120409),(7,t120410)])
theorem t83400_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,7,0,10,5,4] [] [] t83400 = true := by
  dsimp only [t83400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120407_ok,t120408_ok,t120409_ok,t120410_ok]
  decide +kernel
def t83399 : CertTree := (.branch false t120403 [(2,t120404),(5,t120405),(8,t120406)])
theorem t83399_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,7,10,0,5,4] [] [] t83399 = true := by
  dsimp only [t83399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120403_ok,t120404_ok,t120405_ok,t120406_ok]
  decide +kernel
def t83398 : CertTree := (.branch false t120399 [(2,t120400),(7,t120401),(8,t120402)])
theorem t83398_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,7,0,0,5,4] [] [] t83398 = true := by
  dsimp only [t83398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120399_ok,t120400_ok,t120401_ok,t120402_ok]
  decide +kernel
def t83397 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t83397_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,7,0,0,5,4] [] [] t83397 = true := by
  decide +kernel
def t83396 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83396_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,7,0,0,5,4] [10] [] t83396 = true := by
  decide +kernel
def t83395 : CertTree := (.branch false t120395 [(2,t120396),(4,t120397),(6,t120398)])
theorem t83395_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,10,8,5,4] [] [] t83395 = true := by
  dsimp only [t83395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120395_ok,t120396_ok,t120397_ok,t120398_ok]
  decide +kernel
def t83394 : CertTree := (.conflictDup 5 7 8 11)
theorem t83394_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,10,0,8,5,4] [] [] t83394 = true := by
  decide +kernel
def t83393 : CertTree := (.conflictDup 4 6 8 11)
theorem t83393_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,0,0,8,5,4] [] [] t83393 = true := by
  decide +kernel
def t83392 : CertTree := (.conflictDup 0 3 8 10)
theorem t83392_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,0,0,8,5,4] [] [] t83392 = true := by
  decide +kernel
def t83391 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t83391_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,0,8,5,4] [10] [] t83391 = true := by
  decide +kernel
def t83390 : CertTree := (.branch false t120391 [(2,t120392),(4,t120393),(6,t120394)])
theorem t83390_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,8,10,5,4] [] [] t83390 = true := by
  dsimp only [t83390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120391_ok,t120392_ok,t120393_ok,t120394_ok]
  decide +kernel
def t83389 : CertTree := (.branch false t120387 [(2,t120388),(4,t120389),(8,t120390)])
theorem t83389_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,10,8,0,5,4] [] [] t83389 = true := by
  dsimp only [t83389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120387_ok,t120388_ok,t120389_ok,t120390_ok]
  decide +kernel
def t83388 : CertTree := (.branch false t120383 [(2,t120384),(6,t120385),(8,t120386)])
theorem t83388_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,0,8,0,5,4] [] [] t83388 = true := by
  dsimp only [t83388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120383_ok,t120384_ok,t120385_ok,t120386_ok]
  decide +kernel
def t83387 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t83387_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,0,8,0,5,4] [] [] t83387 = true := by
  decide +kernel
def t83386 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83386_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,8,0,5,4] [10] [] t83386 = true := by
  decide +kernel
def t83385 : CertTree := (.conflictDup 5 7 8 10)
theorem t83385_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,0,10,5,4] [] [] t83385 = true := by
  decide +kernel
def t83384 : CertTree := (.branch false t120379 [(2,t120380),(4,t120381),(8,t120382)])
theorem t83384_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,10,0,5,4] [] [] t83384 = true := by
  dsimp only [t83384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120379_ok,t120380_ok,t120381_ok,t120382_ok]
  decide +kernel
def t83383 : CertTree := (.branch false t120375 [(2,t120376),(7,t120377),(8,t120378)])
theorem t83383_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,8,0,0,5,4] [] [] t83383 = true := by
  dsimp only [t83383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120375_ok,t120376_ok,t120377_ok,t120378_ok]
  decide +kernel
def t83382 : CertTree := (.dual 10000 [(3333,p 0x548420314a),(3334,p 0x4c8420294a),(3333,p 0x4210)] [])
theorem t83382_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,8,0,0,5,4] [] [] t83382 = true := by
  decide +kernel
def t83381 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83381_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,0,0,5,4] [10] [] t83381 = true := by
  decide +kernel
def t83380 : CertTree := (.conflictDup 4 6 8 10)
theorem t83380_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,0,10,5,4] [] [] t83380 = true := by
  decide +kernel
def t83379 : CertTree := (.branch false t120371 [(2,t120372),(6,t120373),(8,t120374)])
theorem t83379_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,10,0,5,4] [] [] t83379 = true := by
  dsimp only [t83379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120371_ok,t120372_ok,t120373_ok,t120374_ok]
  decide +kernel
def t83378 : CertTree := (.branch false t120367 [(2,t120368),(7,t120369),(8,t120370)])
theorem t83378_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,10,0,0,5,4] [] [] t83378 = true := by
  dsimp only [t83378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120367_ok,t120368_ok,t120369_ok,t120370_ok]
  decide +kernel
def t83377 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t83377_ok : checkTreeNode 12 85 11 [1,2,10,6,8,7,0,0,0,5,4] [] [] t83377 = true := by
  decide +kernel
def t83376 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83376_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,0,0,5,4] [10] [] t83376 = true := by
  decide +kernel
def t83375 : CertTree := (.branch false t120363 [(2,t120364),(5,t120365),(6,t120366)])
theorem t83375_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,0,8,10,5,4] [] [] t83375 = true := by
  dsimp only [t83375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120363_ok,t120364_ok,t120365_ok,t120366_ok]
  decide +kernel
def t83374 : CertTree := (.branch false t120359 [(2,t120360),(5,t120361),(8,t120362)])
theorem t83374_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,10,8,0,5,4] [] [] t83374 = true := by
  dsimp only [t83374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120359_ok,t120360_ok,t120361_ok,t120362_ok]
  decide +kernel
def t83373 : CertTree := (.branch false t120355 [(2,t120356),(6,t120357),(8,t120358)])
theorem t83373_ok : checkTreeNode 12 85 11 [1,2,0,6,7,10,0,8,0,5,4] [] [] t83373 = true := by
  dsimp only [t83373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120355_ok,t120356_ok,t120357_ok,t120358_ok]
  decide +kernel
def t83372 : CertTree := (.conflictDup 0 3 3 5)
theorem t83372_ok : checkTreeNode 12 85 11 [1,2,10,6,7,0,0,8,0,5,4] [] [] t83372 = true := by
  decide +kernel
def t83371 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83371_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,0,8,0,5,4] [10] [] t83371 = true := by
  decide +kernel
def t83370 : CertTree := (.branch false t120351 [(2,t120352),(5,t120353),(7,t120354)])
theorem t83370_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,8,0,10,5,4] [] [] t83370 = true := by
  dsimp only [t83370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120351_ok,t120352_ok,t120353_ok,t120354_ok]
  decide +kernel
def t83369 : CertTree := (.branch false t120347 [(2,t120348),(5,t120349),(8,t120350)])
theorem t83369_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,8,10,0,5,4] [] [] t83369 = true := by
  dsimp only [t83369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120347_ok,t120348_ok,t120349_ok,t120350_ok]
  decide +kernel
def t83368 : CertTree := (.branch false t120343 [(2,t120344),(7,t120345),(8,t120346)])
theorem t83368_ok : checkTreeNode 12 85 11 [1,2,0,6,7,10,8,0,0,5,4] [] [] t83368 = true := by
  dsimp only [t83368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120343_ok,t120344_ok,t120345_ok,t120346_ok]
  decide +kernel
def t83367 : CertTree := (.conflictDup 0 3 3 5)
theorem t83367_ok : checkTreeNode 12 85 11 [1,2,10,6,7,0,8,0,0,5,4] [] [] t83367 = true := by
  decide +kernel
def t83366 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83366_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,8,0,0,5,4] [10] [] t83366 = true := by
  decide +kernel
def t83365 : CertTree := (.conflictDup 4 6 8 10)
theorem t83365_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,0,10,5,4] [] [] t83365 = true := by
  decide +kernel
def t83364 : CertTree := (.branch false t120339 [(2,t120340),(6,t120341),(8,t120342)])
theorem t83364_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,10,0,5,4] [] [] t83364 = true := by
  dsimp only [t83364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120339_ok,t120340_ok,t120341_ok,t120342_ok]
  decide +kernel
def t83363 : CertTree := (.branch false t120335 [(2,t120336),(7,t120337),(8,t120338)])
theorem t83363_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,10,0,0,5,4] [] [] t83363 = true := by
  dsimp only [t83363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120335_ok,t120336_ok,t120337_ok,t120338_ok]
  decide +kernel
def t83362 : CertTree := (.conflictDup 0 3 3 5)
theorem t83362_ok : checkTreeNode 12 85 11 [1,2,10,6,7,8,0,0,0,5,4] [] [] t83362 = true := by
  decide +kernel
def t83361 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83361_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,0,0,5,4] [10] [] t83361 = true := by
  decide +kernel
def t82973 : CertTree := (.branch false t120271 [(2,t120272),(3,t120273),(8,t120274)])
theorem t82973_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,7,5,0,6,4] [] [] t82973 = true := by
  dsimp only [t82973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120271_ok,t120272_ok,t120273_ok,t120274_ok]
  decide +kernel
def t82972 : CertTree := (.branch false t120267 [(2,t120268),(4,t120269),(8,t120270)])
theorem t82972_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,7,5,0,6,4] [] [] t82972 = true := by
  dsimp only [t82972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120267_ok,t120268_ok,t120269_ok,t120270_ok]
  decide +kernel
def t82971 : CertTree := (.branch false t120263 [(2,t120264),(3,t120265),(8,t120266)])
theorem t82971_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,7,5,0,6,4] [] [] t82971 = true := by
  dsimp only [t82971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120263_ok,t120264_ok,t120265_ok,t120266_ok]
  decide +kernel
def t82970 : CertTree := (.branch false t120259 [(2,t120260),(5,t120261),(8,t120262)])
theorem t82970_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,7,5,0,6,4] [] [] t82970 = true := by
  dsimp only [t82970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120259_ok,t120260_ok,t120261_ok,t120262_ok]
  decide +kernel
def t82969 : CertTree := (.branch false t120255 [(2,t120256),(4,t120257),(8,t120258)])
theorem t82969_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,7,5,0,6,4] [] [] t82969 = true := by
  dsimp only [t82969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120255_ok,t120256_ok,t120257_ok,t120258_ok]
  decide +kernel
def t82968 : CertTree := (.branch false t120251 [(2,t120252),(5,t120253),(8,t120254)])
theorem t82968_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,7,5,0,6,4] [] [] t82968 = true := by
  dsimp only [t82968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120251_ok,t120252_ok,t120253_ok,t120254_ok]
  decide +kernel
def t47664 : CertTree := (.branch false t83411 [(2,t83412),(4,t83413),(5,t83414),(7,t83415)])
theorem t47664_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,7,0,8,5,4] [] [] t47664 = true := by
  dsimp only [t47664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83411_ok,t83412_ok,t83413_ok,t83414_ok,t83415_ok]
  decide +kernel
def t47663 : CertTree := (.branch false t83406 [(2,t83407),(4,t83408),(5,t83409),(8,t83410)])
theorem t47663_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,7,8,0,5,4] [] [] t47663 = true := by
  dsimp only [t47663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83406_ok,t83407_ok,t83408_ok,t83409_ok,t83410_ok]
  decide +kernel
def t47662 : CertTree := (.branch false t83401 [(2,t83402),(4,t83403),(7,t83404),(8,t83405)])
theorem t47662_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,0,0,5,4] [] [] t47662 = true := by
  dsimp only [t47662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83401_ok,t83402_ok,t83403_ok,t83404_ok,t83405_ok]
  decide +kernel
def t47661 : CertTree := (.branch false t83396 [(2,t83397),(5,t83398),(7,t83399),(8,t83400)])
theorem t47661_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,7,0,0,5,4] [] [] t47661 = true := by
  dsimp only [t47661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83396_ok,t83397_ok,t83398_ok,t83399_ok,t83400_ok]
  decide +kernel
def t47660 : CertTree := (.branch false t83391 [(2,t83392),(4,t83393),(6,t83394),(7,t83395)])
theorem t47660_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,0,8,5,4] [] [] t47660 = true := by
  dsimp only [t47660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83391_ok,t83392_ok,t83393_ok,t83394_ok,t83395_ok]
  decide +kernel
def t47659 : CertTree := (.branch false t83386 [(2,t83387),(4,t83388),(6,t83389),(8,t83390)])
theorem t47659_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,8,0,5,4] [] [] t47659 = true := by
  dsimp only [t47659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83386_ok,t83387_ok,t83388_ok,t83389_ok,t83390_ok]
  decide +kernel
def t47658 : CertTree := (.branch false t83381 [(2,t83382),(4,t83383),(7,t83384),(8,t83385)])
theorem t47658_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,0,0,5,4] [] [] t47658 = true := by
  dsimp only [t47658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83381_ok,t83382_ok,t83383_ok,t83384_ok,t83385_ok]
  decide +kernel
def t47657 : CertTree := (.branch false t83376 [(2,t83377),(6,t83378),(7,t83379),(8,t83380)])
theorem t47657_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,0,0,5,4] [] [] t47657 = true := by
  dsimp only [t47657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83376_ok,t83377_ok,t83378_ok,t83379_ok,t83380_ok]
  decide +kernel
def t47656 : CertTree := (.branch false t83371 [(2,t83372),(5,t83373),(6,t83374),(8,t83375)])
theorem t47656_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,0,8,0,5,4] [] [] t47656 = true := by
  dsimp only [t47656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83371_ok,t83372_ok,t83373_ok,t83374_ok,t83375_ok]
  decide +kernel
def t47655 : CertTree := (.branch false t83366 [(2,t83367),(5,t83368),(7,t83369),(8,t83370)])
theorem t47655_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,8,0,0,5,4] [] [] t47655 = true := by
  dsimp only [t47655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83366_ok,t83367_ok,t83368_ok,t83369_ok,t83370_ok]
  decide +kernel
def t47654 : CertTree := (.branch false t83361 [(2,t83362),(6,t83363),(7,t83364),(8,t83365)])
theorem t47654_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,0,0,5,4] [] [] t47654 = true := by
  dsimp only [t47654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83361_ok,t83362_ok,t83363_ok,t83364_ok,t83365_ok]
  decide +kernel
def t47301 : CertTree := (.conflictDup 5 7 8 10)
theorem t47301_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,7,5,9,6,4] [] [] t47301 = true := by
  decide +kernel
def t47300 : CertTree := (.advance 9 11 t82973)
theorem t47300_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,7,5,0,6,4] [] [] t47300 = true := by
  dsimp only [t47300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82973_ok]
  decide +kernel
def t47299 : CertTree := (.advance 9 11 t82972)
theorem t47299_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,7,5,0,6,4] [] [] t47299 = true := by
  dsimp only [t47299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82972_ok]
  decide +kernel
def t47298 : CertTree := (.conflictDup 0 3 6 8)
theorem t47298_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,7,5,0,6,4] [] [] t47298 = true := by
  decide +kernel
def t47297 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t47297_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,7,5,0,6,4] [9] [] t47297 = true := by
  decide +kernel
def t47296 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47296_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,5,9,6,4] [] [] t47296 = true := by
  decide +kernel
def t47295 : CertTree := (.advance 9 11 t82971)
theorem t47295_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,7,5,0,6,4] [] [] t47295 = true := by
  dsimp only [t47295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82971_ok]
  decide +kernel
def t47294 : CertTree := (.advance 9 11 t82970)
theorem t47294_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,7,5,0,6,4] [] [] t47294 = true := by
  dsimp only [t47294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82970_ok]
  decide +kernel
def t47293 : CertTree := (.conflictDup 0 3 6 8)
theorem t47293_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,7,5,0,6,4] [] [] t47293 = true := by
  decide +kernel
def t47292 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47292_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,5,0,6,4] [9] [] t47292 = true := by
  decide +kernel
def t47291 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47291_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,5,9,6,4] [] [] t47291 = true := by
  decide +kernel
def t47290 : CertTree := (.advance 9 11 t82969)
theorem t47290_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,7,5,0,6,4] [] [] t47290 = true := by
  dsimp only [t47290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82969_ok]
  decide +kernel
def t47289 : CertTree := (.advance 9 11 t82968)
theorem t47289_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,7,5,0,6,4] [] [] t47289 = true := by
  dsimp only [t47289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82968_ok]
  decide +kernel
def t47288 : CertTree := (.conflictDup 0 3 6 8)
theorem t47288_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,7,5,0,6,4] [] [] t47288 = true := by
  decide +kernel
def t47287 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t47287_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,5,0,6,4] [9] [] t47287 = true := by
  decide +kernel
def t24194 : CertTree := (.advance 9 11 t47664)
theorem t24194_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,0,8,5,4] [] [] t24194 = true := by
  dsimp only [t24194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47664_ok]
  decide +kernel
def t24193 : CertTree := (.advance 9 11 t47663)
theorem t24193_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,8,0,5,4] [] [] t24193 = true := by
  dsimp only [t24193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47663_ok]
  decide +kernel
def t24192 : CertTree := (.advance 9 11 t47662)
theorem t24192_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,7,0,0,5,4] [] [] t24192 = true := by
  dsimp only [t24192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47662_ok]
  decide +kernel
def t24191 : CertTree := (.advance 9 11 t47661)
theorem t24191_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,7,0,0,5,4] [] [] t24191 = true := by
  dsimp only [t24191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47661_ok]
  decide +kernel
def t24190 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t24190_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,7,0,0,5,4] [] [] t24190 = true := by
  decide +kernel
def t24189 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24189_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,0,0,5,4] [8] [] t24189 = true := by
  decide +kernel
def t24188 : CertTree := (.advance 9 11 t47660)
theorem t24188_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,0,8,5,4] [] [] t24188 = true := by
  dsimp only [t24188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47660_ok]
  decide +kernel
def t24187 : CertTree := (.advance 9 11 t47659)
theorem t24187_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,8,0,5,4] [] [] t24187 = true := by
  dsimp only [t24187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47659_ok]
  decide +kernel
def t24186 : CertTree := (.advance 9 11 t47658)
theorem t24186_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,8,0,0,5,4] [] [] t24186 = true := by
  dsimp only [t24186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47658_ok]
  decide +kernel
def t24185 : CertTree := (.advance 9 11 t47657)
theorem t24185_ok : checkTreeNode 12 85 9 [1,2,0,6,8,7,0,0,0,5,4] [] [] t24185 = true := by
  dsimp only [t24185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47657_ok]
  decide +kernel
def t24184 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t24184_ok : checkTreeNode 12 85 9 [1,2,8,6,0,7,0,0,0,5,4] [] [] t24184 = true := by
  decide +kernel
def t24183 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24183_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,0,0,5,4] [8] [] t24183 = true := by
  decide +kernel
def t24182 : CertTree := (.conflictDup 3 5 8 10)
theorem t24182_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,0,8,5,4] [] [] t24182 = true := by
  decide +kernel
def t24181 : CertTree := (.advance 9 11 t47656)
theorem t24181_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,8,0,5,4] [] [] t24181 = true := by
  dsimp only [t24181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47656_ok]
  decide +kernel
def t24180 : CertTree := (.advance 9 11 t47655)
theorem t24180_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,8,0,0,5,4] [] [] t24180 = true := by
  dsimp only [t24180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47655_ok]
  decide +kernel
def t24179 : CertTree := (.advance 9 11 t47654)
theorem t24179_ok : checkTreeNode 12 85 9 [1,2,0,6,7,8,0,0,0,5,4] [] [] t24179 = true := by
  dsimp only [t24179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47654_ok]
  decide +kernel
def t24178 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t24178_ok : checkTreeNode 12 85 9 [1,2,8,6,7,0,0,0,0,5,4] [] [] t24178 = true := by
  decide +kernel
def t24177 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t24177_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,0,0,5,4] [8] [] t24177 = true := by
  decide +kernel
def t24008 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t24008_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,5,8,6,4] [] [] t24008 = true := by
  decide +kernel
def t24007 : CertTree := (.branch false t47297 [(2,t47298),(3,t47299),(4,t47300),(8,t47301)])
theorem t24007_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,5,0,6,4] [] [] t24007 = true := by
  dsimp only [t24007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47297_ok,t47298_ok,t47299_ok,t47300_ok,t47301_ok]
  decide +kernel
def t24006 : CertTree := (.branch false t47292 [(2,t47293),(3,t47294),(5,t47295),(8,t47296)])
theorem t24006_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,5,0,6,4] [] [] t24006 = true := by
  dsimp only [t24006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47292_ok,t47293_ok,t47294_ok,t47295_ok,t47296_ok]
  decide +kernel
def t24005 : CertTree := (.branch false t47287 [(2,t47288),(4,t47289),(5,t47290),(8,t47291)])
theorem t24005_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,5,0,6,4] [] [] t24005 = true := by
  dsimp only [t24005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47287_ok,t47288_ok,t47289_ok,t47290_ok,t47291_ok]
  decide +kernel
def t24004 : CertTree := (.conflictDup 1 3 9 11)
theorem t24004_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,5,0,6,4] [] [] t24004 = true := by
  decide +kernel
def t24003 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t24003_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,5,0,6,4] [8] [] t24003 = true := by
  decide +kernel
def t11467 : CertTree := (.branch false t24189 [(2,t24190),(4,t24191),(5,t24192),(7,t24193),(8,t24194)])
theorem t11467_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,7,0,0,5,4] [] [] t11467 = true := by
  dsimp only [t11467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24189_ok,t24190_ok,t24191_ok,t24192_ok,t24193_ok,t24194_ok]
  decide +kernel
def t11466 : CertTree := (.branch false t24183 [(2,t24184),(4,t24185),(6,t24186),(7,t24187),(8,t24188)])
theorem t11466_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,0,0,0,5,4] [] [] t11466 = true := by
  dsimp only [t11466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24183_ok,t24184_ok,t24185_ok,t24186_ok,t24187_ok,t24188_ok]
  decide +kernel
def t11465 : CertTree := (.branch false t24177 [(2,t24178),(5,t24179),(6,t24180),(7,t24181),(8,t24182)])
theorem t11465_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,0,0,0,5,4] [] [] t11465 = true := by
  dsimp only [t11465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24177_ok,t24178_ok,t24179_ok,t24180_ok,t24181_ok,t24182_ok]
  decide +kernel
def t11464 : CertTree := (.conflictDup 1 3 9 11)
theorem t11464_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,0,0,0,5,4] [] [] t11464 = true := by
  decide +kernel
def t11463 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t11463_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,0,0,5,4] [7] [] t11463 = true := by
  decide +kernel
def t11420 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t11420_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,5,7,6,4] [] [] t11420 = true := by
  decide +kernel
def t11419 : CertTree := (.branch false t24003 [(2,t24004),(3,t24005),(4,t24006),(5,t24007),(8,t24008)])
theorem t11419_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,5,0,6,4] [] [] t11419 = true := by
  dsimp only [t11419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24003_ok,t24004_ok,t24005_ok,t24006_ok,t24007_ok,t24008_ok]
  decide +kernel
end Pure12L85
