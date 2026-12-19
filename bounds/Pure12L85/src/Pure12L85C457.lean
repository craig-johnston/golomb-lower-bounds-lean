import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t158638 : CertTree := (.conflictDup 5 7 7 9)
theorem t158638_ok : checkTreeNode 12 85 13 [1,2,0,5,9,12,6,10,8,7,4] [] [] t158638 = true := by
  decide +kernel
def t158637 : CertTree := (.conflictDup 1 4 8 11)
theorem t158637_ok : checkTreeNode 12 85 13 [1,2,12,5,9,0,6,10,8,7,4] [] [] t158637 = true := by
  decide +kernel
def t158636 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158636_ok : checkTreeNode 12 85 13 [1,2,0,5,9,0,6,10,8,7,4] [12] [] t158636 = true := by
  decide +kernel
def t158635 : CertTree := (.conflictDup 4 6 8 11)
theorem t158635_ok : checkTreeNode 12 85 13 [1,2,0,5,12,9,6,8,10,7,4] [] [] t158635 = true := by
  decide +kernel
def t158634 : CertTree := (.conflictDup 2 4 8 10)
theorem t158634_ok : checkTreeNode 12 85 13 [1,2,12,5,0,9,6,8,10,7,4] [] [] t158634 = true := by
  decide +kernel
def t158633 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158633_ok : checkTreeNode 12 85 13 [1,2,0,5,0,9,6,8,10,7,4] [12] [] t158633 = true := by
  decide +kernel
def t158632 : CertTree := (.conflictDup 4 6 6 8)
theorem t158632_ok : checkTreeNode 12 85 13 [1,2,0,5,10,8,6,12,9,7,4] [] [] t158632 = true := by
  decide +kernel
def t158631 : CertTree := (.conflictDup 0 4 8 11)
theorem t158631_ok : checkTreeNode 12 85 13 [1,2,12,5,10,8,6,0,9,7,4] [] [] t158631 = true := by
  decide +kernel
def t158630 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158630_ok : checkTreeNode 12 85 13 [1,2,0,5,10,8,6,0,9,7,4] [12] [] t158630 = true := by
  decide +kernel
def t158629 : CertTree := (.conflictDup 3 5 8 10)
theorem t158629_ok : checkTreeNode 12 85 13 [1,2,0,5,12,8,6,9,10,7,4] [] [] t158629 = true := by
  decide +kernel
def t158628 : CertTree := (.conflictDup 2 4 8 10)
theorem t158628_ok : checkTreeNode 12 85 13 [1,2,12,5,0,8,6,9,10,7,4] [] [] t158628 = true := by
  decide +kernel
def t158627 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158627_ok : checkTreeNode 12 85 13 [1,2,0,5,0,8,6,9,10,7,4] [12] [] t158627 = true := by
  decide +kernel
def t158626 : CertTree := (.conflictDup 4 7 7 10)
theorem t158626_ok : checkTreeNode 12 85 13 [1,2,0,5,8,12,6,9,10,7,4] [] [] t158626 = true := by
  decide +kernel
def t158625 : CertTree := (.conflictDup 2 4 8 10)
theorem t158625_ok : checkTreeNode 12 85 13 [1,2,12,5,8,0,6,9,10,7,4] [] [] t158625 = true := by
  decide +kernel
def t158624 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158624_ok : checkTreeNode 12 85 13 [1,2,0,5,8,0,6,9,10,7,4] [12] [] t158624 = true := by
  decide +kernel
def t158623 : CertTree := (.conflictDup 3 6 8 11)
theorem t158623_ok : checkTreeNode 12 85 13 [1,2,0,5,8,10,6,9,12,7,4] [] [] t158623 = true := by
  decide +kernel
def t158622 : CertTree := (.conflictDup 0 3 6 8)
theorem t158622_ok : checkTreeNode 12 85 13 [1,2,12,5,8,10,6,9,0,7,4] [] [] t158622 = true := by
  decide +kernel
def t158621 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158621_ok : checkTreeNode 12 85 13 [1,2,0,5,8,10,6,9,0,7,4] [12] [] t158621 = true := by
  decide +kernel
def t158620 : CertTree := (.conflictDup 4 7 8 11)
theorem t158620_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,6,10,12,7,4] [] [] t158620 = true := by
  decide +kernel
def t158619 : CertTree := (.conflictDup 2 5 5 8)
theorem t158619_ok : checkTreeNode 12 85 13 [1,2,12,5,8,9,6,10,0,7,4] [] [] t158619 = true := by
  decide +kernel
def t158618 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158618_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,6,10,0,7,4] [12] [] t158618 = true := by
  decide +kernel
def t119360 : CertTree := (.branch false t158636 [(2,t158637),(5,t158638)])
theorem t119360_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,6,10,8,7,4] [] [] t119360 = true := by
  dsimp only [t119360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158636_ok,t158637_ok,t158638_ok]
  decide +kernel
def t119359 : CertTree := (.branch false t158633 [(2,t158634),(4,t158635)])
theorem t119359_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,6,8,10,7,4] [] [] t119359 = true := by
  dsimp only [t119359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158633_ok,t158634_ok,t158635_ok]
  decide +kernel
def t119358 : CertTree := (.branch false t158630 [(2,t158631),(7,t158632)])
theorem t119358_ok : checkTreeNode 12 85 12 [1,2,0,5,10,8,6,0,9,7,4] [] [] t119358 = true := by
  dsimp only [t119358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158630_ok,t158631_ok,t158632_ok]
  decide +kernel
def t119357 : CertTree := (.branch false t158627 [(2,t158628),(4,t158629)])
theorem t119357_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,6,9,10,7,4] [] [] t119357 = true := by
  dsimp only [t119357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158627_ok,t158628_ok,t158629_ok]
  decide +kernel
def t119356 : CertTree := (.branch false t158624 [(2,t158625),(5,t158626)])
theorem t119356_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,6,9,10,7,4] [] [] t119356 = true := by
  dsimp only [t119356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158624_ok,t158625_ok,t158626_ok]
  decide +kernel
def t119355 : CertTree := (.branch false t158621 [(2,t158622),(8,t158623)])
theorem t119355_ok : checkTreeNode 12 85 12 [1,2,0,5,8,10,6,9,0,7,4] [] [] t119355 = true := by
  dsimp only [t119355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158621_ok,t158622_ok,t158623_ok]
  decide +kernel
def t119354 : CertTree := (.branch false t158618 [(2,t158619),(8,t158620)])
theorem t119354_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,6,10,0,7,4] [] [] t119354 = true := by
  dsimp only [t119354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158618_ok,t158619_ok,t158620_ok]
  decide +kernel
def t119353 : CertTree := (.conflictDup 4 6 7 9)
theorem t119353_ok : checkTreeNode 12 85 12 [1,2,0,5,10,8,6,11,7,9,4] [] [] t119353 = true := by
  decide +kernel
def t119352 : CertTree := (.conflictDup 1 3 9 11)
theorem t119352_ok : checkTreeNode 12 85 12 [1,2,11,5,10,8,6,0,7,9,4] [] [] t119352 = true := by
  decide +kernel
def t119351 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119351_ok : checkTreeNode 12 85 12 [1,2,0,5,10,8,6,0,7,9,4] [11] [] t119351 = true := by
  decide +kernel
def t119350 : CertTree := (.conflictDup 3 5 6 8)
theorem t119350_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,6,10,9,8,4] [] [] t119350 = true := by
  decide +kernel
def t119349 : CertTree := (.conflictDup 0 4 7 9)
theorem t119349_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,6,10,9,8,4] [] [] t119349 = true := by
  decide +kernel
def t119348 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t119348_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,6,10,9,8,4] [11] [] t119348 = true := by
  decide +kernel
def t119347 : CertTree := (.conflictDup 4 7 7 9)
theorem t119347_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,6,11,10,9,4] [] [] t119347 = true := by
  decide +kernel
def t119346 : CertTree := (.conflictDup 1 3 9 11)
theorem t119346_ok : checkTreeNode 12 85 12 [1,2,11,5,7,8,6,0,10,9,4] [] [] t119346 = true := by
  decide +kernel
def t119345 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119345_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,6,0,10,9,4] [11] [] t119345 = true := by
  decide +kernel
def t81508 : CertTree := (.advance 9 11 t119360)
theorem t81508_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,6,10,8,7,4] [] [] t81508 = true := by
  dsimp only [t81508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119360_ok]
  decide +kernel
def t81507 : CertTree := (.conflictDup 4 6 8 11)
theorem t81507_ok : checkTreeNode 12 85 11 [1,2,0,5,9,10,6,0,8,7,4] [] [] t81507 = true := by
  decide +kernel
def t81506 : CertTree := (.conflictDup 2 4 8 10)
theorem t81506_ok : checkTreeNode 12 85 11 [1,2,10,5,9,0,6,0,8,7,4] [] [] t81506 = true := by
  decide +kernel
def t81505 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81505_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,6,0,8,7,4] [10] [] t81505 = true := by
  decide +kernel
def t81504 : CertTree := (.conflictDup 5 7 8 10)
theorem t81504_ok : checkTreeNode 12 85 11 [1,2,0,5,0,10,6,8,9,7,4] [] [] t81504 = true := by
  decide +kernel
def t81503 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81503_ok : checkTreeNode 12 85 11 [1,2,0,5,10,0,6,8,9,7,4] [] [] t81503 = true := by
  decide +kernel
def t81502 : CertTree := (.conflictDup 1 4 7 9)
theorem t81502_ok : checkTreeNode 12 85 11 [1,2,10,5,0,0,6,8,9,7,4] [] [] t81502 = true := by
  decide +kernel
def t81501 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81501_ok : checkTreeNode 12 85 11 [1,2,0,5,0,0,6,8,9,7,4] [10] [] t81501 = true := by
  decide +kernel
def t81500 : CertTree := (.advance 9 11 t119359)
theorem t81500_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,6,8,10,7,4] [] [] t81500 = true := by
  dsimp only [t81500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119359_ok]
  decide +kernel
def t81499 : CertTree := (.conflictDup 3 5 5 7)
theorem t81499_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,6,8,0,7,4] [] [] t81499 = true := by
  decide +kernel
def t81498 : CertTree := (.conflictDup 2 4 5 7)
theorem t81498_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,6,8,0,7,4] [] [] t81498 = true := by
  decide +kernel
def t81497 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81497_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,6,8,0,7,4] [10] [] t81497 = true := by
  decide +kernel
def t81496 : CertTree := (.conflictDup 6 8 8 10)
theorem t81496_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,6,10,9,7,4] [] [] t81496 = true := by
  decide +kernel
def t81495 : CertTree := (.advance 9 11 t119358)
theorem t81495_ok : checkTreeNode 12 85 11 [1,2,0,5,10,8,6,0,9,7,4] [] [] t81495 = true := by
  dsimp only [t81495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119358_ok]
  decide +kernel
def t81494 : CertTree := (.dual 2 [(1,p 0x8420314a),(1,p 0x4210)] [])
theorem t81494_ok : checkTreeNode 12 85 11 [1,2,10,5,0,8,6,0,9,7,4] [] [] t81494 = true := by
  decide +kernel
def t81493 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81493_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,6,0,9,7,4] [10] [] t81493 = true := by
  decide +kernel
def t81492 : CertTree := (.advance 9 11 t119357)
theorem t81492_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,6,9,10,7,4] [] [] t81492 = true := by
  dsimp only [t81492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119357_ok]
  decide +kernel
def t81491 : CertTree := (.conflictDup 3 5 6 8)
theorem t81491_ok : checkTreeNode 12 85 11 [1,2,0,5,10,8,6,9,0,7,4] [] [] t81491 = true := by
  decide +kernel
def t81490 : CertTree := (.conflictDup 2 4 6 8)
theorem t81490_ok : checkTreeNode 12 85 11 [1,2,10,5,0,8,6,9,0,7,4] [] [] t81490 = true := by
  decide +kernel
def t81489 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81489_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,6,9,0,7,4] [10] [] t81489 = true := by
  decide +kernel
def t81488 : CertTree := (.conflictDup 6 8 8 10)
theorem t81488_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,6,10,9,7,4] [] [] t81488 = true := by
  decide +kernel
def t81487 : CertTree := (.conflictDup 5 7 8 10)
theorem t81487_ok : checkTreeNode 12 85 11 [1,2,0,5,8,10,6,0,9,7,4] [] [] t81487 = true := by
  decide +kernel
def t81486 : CertTree := (.conflictDup 0 3 3 5)
theorem t81486_ok : checkTreeNode 12 85 11 [1,2,10,5,8,0,6,0,9,7,4] [] [] t81486 = true := by
  decide +kernel
def t81485 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81485_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,6,0,9,7,4] [10] [] t81485 = true := by
  decide +kernel
def t81484 : CertTree := (.advance 9 11 t119356)
theorem t81484_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,6,9,10,7,4] [] [] t81484 = true := by
  dsimp only [t81484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119356_ok]
  decide +kernel
def t81483 : CertTree := (.advance 9 11 t119355)
theorem t81483_ok : checkTreeNode 12 85 11 [1,2,0,5,8,10,6,9,0,7,4] [] [] t81483 = true := by
  dsimp only [t81483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119355_ok]
  decide +kernel
def t81482 : CertTree := (.conflictDup 2 4 6 8)
theorem t81482_ok : checkTreeNode 12 85 11 [1,2,10,5,8,0,6,9,0,7,4] [] [] t81482 = true := by
  decide +kernel
def t81481 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t81481_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,6,9,0,7,4] [10] [] t81481 = true := by
  decide +kernel
def t81480 : CertTree := (.conflictDup 4 6 8 10)
theorem t81480_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,6,0,10,7,4] [] [] t81480 = true := by
  decide +kernel
def t81479 : CertTree := (.advance 9 11 t119354)
theorem t81479_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,6,10,0,7,4] [] [] t81479 = true := by
  dsimp only [t81479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119354_ok]
  decide +kernel
def t81478 : CertTree := (.conflictDup 2 4 5 7)
theorem t81478_ok : checkTreeNode 12 85 11 [1,2,10,5,8,9,6,0,0,7,4] [] [] t81478 = true := by
  decide +kernel
def t81477 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81477_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,6,0,0,7,4] [10] [] t81477 = true := by
  decide +kernel
def t81476 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81476_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,6,10,7,8,4] [] [] t81476 = true := by
  decide +kernel
def t81475 : CertTree := (.conflictDup 4 6 8 11)
theorem t81475_ok : checkTreeNode 12 85 11 [1,2,0,5,9,10,6,0,7,8,4] [] [] t81475 = true := by
  decide +kernel
def t81474 : CertTree := (.conflictDup 1 3 9 11)
theorem t81474_ok : checkTreeNode 12 85 11 [1,2,10,5,9,0,6,0,7,8,4] [] [] t81474 = true := by
  decide +kernel
def t81473 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81473_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,6,0,7,8,4] [10] [] t81473 = true := by
  decide +kernel
def t81472 : CertTree := (.conflictDup 6 8 8 10)
theorem t81472_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,6,10,7,9,4] [] [] t81472 = true := by
  decide +kernel
def t81471 : CertTree := (.branch false t119351 [(2,t119352),(7,t119353)])
theorem t81471_ok : checkTreeNode 12 85 11 [1,2,0,5,10,8,6,0,7,9,4] [] [] t81471 = true := by
  dsimp only [t81471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119351_ok,t119352_ok,t119353_ok]
  decide +kernel
def t81470 : CertTree := (.conflictDup 0 3 9 11)
theorem t81470_ok : checkTreeNode 12 85 11 [1,2,10,5,0,8,6,0,7,9,4] [] [] t81470 = true := by
  decide +kernel
def t81469 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81469_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,6,0,7,9,4] [10] [] t81469 = true := by
  decide +kernel
def t81468 : CertTree := (.conflictDup 4 6 8 10)
theorem t81468_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,6,0,7,10,4] [] [] t81468 = true := by
  decide +kernel
def t81467 : CertTree := (.conflictDup 4 6 7 9)
theorem t81467_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,6,10,7,0,4] [] [] t81467 = true := by
  decide +kernel
def t81466 : CertTree := (.conflictDup 2 4 5 7)
theorem t81466_ok : checkTreeNode 12 85 11 [1,2,10,5,8,9,6,0,7,0,4] [] [] t81466 = true := by
  decide +kernel
def t81465 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81465_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,6,0,7,0,4] [10] [] t81465 = true := by
  decide +kernel
def t81464 : CertTree := (.conflictDup 5 8 8 11)
theorem t81464_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,6,7,10,8,4] [] [] t81464 = true := by
  decide +kernel
def t81463 : CertTree := (.conflictDup 3 5 5 7)
theorem t81463_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,6,7,0,8,4] [] [] t81463 = true := by
  decide +kernel
def t81462 : CertTree := (.conflictDup 1 3 9 11)
theorem t81462_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,6,7,0,8,4] [] [] t81462 = true := by
  decide +kernel
def t81461 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81461_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,6,7,0,8,4] [10] [] t81461 = true := by
  decide +kernel
def t81460 : CertTree := (.branch false t119348 [(2,t119349),(4,t119350)])
theorem t81460_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,6,10,9,8,4] [] [] t81460 = true := by
  dsimp only [t81460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119348_ok,t119349_ok,t119350_ok]
  decide +kernel
def t81459 : CertTree := (.conflictDup 4 6 8 10)
theorem t81459_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,6,0,9,8,4] [] [] t81459 = true := by
  decide +kernel
def t81458 : CertTree := (.conflictDup 1 3 9 11)
theorem t81458_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,6,0,9,8,4] [] [] t81458 = true := by
  decide +kernel
def t81457 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81457_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,6,0,9,8,4] [10] [] t81457 = true := by
  decide +kernel
def t81456 : CertTree := (.conflictDup 5 8 8 11)
theorem t81456_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,6,9,10,8,4] [] [] t81456 = true := by
  decide +kernel
def t81455 : CertTree := (.conflictDup 3 5 6 8)
theorem t81455_ok : checkTreeNode 12 85 11 [1,2,0,5,10,7,6,9,0,8,4] [] [] t81455 = true := by
  decide +kernel
def t81454 : CertTree := (.conflictDup 1 3 9 11)
theorem t81454_ok : checkTreeNode 12 85 11 [1,2,10,5,0,7,6,9,0,8,4] [] [] t81454 = true := by
  decide +kernel
def t81453 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81453_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,6,9,0,8,4] [10] [] t81453 = true := by
  decide +kernel
def t81452 : CertTree := (.conflictDup 4 7 8 11)
theorem t81452_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,6,0,10,8,4] [] [] t81452 = true := by
  decide +kernel
def t81451 : CertTree := (.conflictDup 4 6 6 8)
theorem t81451_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,6,10,0,8,4] [] [] t81451 = true := by
  decide +kernel
def t81450 : CertTree := (.conflictDup 1 3 9 11)
theorem t81450_ok : checkTreeNode 12 85 11 [1,2,10,5,9,7,6,0,0,8,4] [] [] t81450 = true := by
  decide +kernel
def t81449 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81449_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,6,0,0,8,4] [10] [] t81449 = true := by
  decide +kernel
def t81448 : CertTree := (.conflictDup 3 5 9 11)
theorem t81448_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,6,0,8,10,4] [] [] t81448 = true := by
  decide +kernel
def t81447 : CertTree := (.conflictDup 4 6 6 8)
theorem t81447_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,6,10,8,0,4] [] [] t81447 = true := by
  decide +kernel
def t81446 : CertTree := (.conflictDup 0 3 5 7)
theorem t81446_ok : checkTreeNode 12 85 11 [1,2,10,5,9,7,6,0,8,0,4] [] [] t81446 = true := by
  decide +kernel
def t81445 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81445_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,6,0,8,0,4] [10] [] t81445 = true := by
  decide +kernel
def t81444 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81444_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,6,10,8,9,4] [] [] t81444 = true := by
  decide +kernel
def t81443 : CertTree := (.conflictDup 4 6 8 10)
theorem t81443_ok : checkTreeNode 12 85 11 [1,2,0,5,7,10,6,0,8,9,4] [] [] t81443 = true := by
  decide +kernel
def t81442 : CertTree := (.conflictDup 0 3 9 11)
theorem t81442_ok : checkTreeNode 12 85 11 [1,2,10,5,7,0,6,0,8,9,4] [] [] t81442 = true := by
  decide +kernel
def t81441 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81441_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,6,0,8,9,4] [10] [] t81441 = true := by
  decide +kernel
def t81440 : CertTree := (.conflictDup 4 7 8 11)
theorem t81440_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,6,0,8,10,4] [] [] t81440 = true := by
  decide +kernel
def t81439 : CertTree := (.conflictDup 4 6 6 8)
theorem t81439_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,6,10,8,0,4] [] [] t81439 = true := by
  decide +kernel
def t81438 : CertTree := (.conflictDup 2 4 5 7)
theorem t81438_ok : checkTreeNode 12 85 11 [1,2,10,5,7,9,6,0,8,0,4] [] [] t81438 = true := by
  decide +kernel
def t81437 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81437_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,6,0,8,0,4] [10] [] t81437 = true := by
  decide +kernel
def t81436 : CertTree := (.branch false t119345 [(2,t119346),(7,t119347)])
theorem t81436_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,6,0,10,9,4] [] [] t81436 = true := by
  dsimp only [t81436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119345_ok,t119346_ok,t119347_ok]
  decide +kernel
def t81435 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t81435_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,6,10,0,9,4] [] [] t81435 = true := by
  decide +kernel
def t81434 : CertTree := (.conflictDup 0 3 9 11)
theorem t81434_ok : checkTreeNode 12 85 11 [1,2,10,5,7,8,6,0,0,9,4] [] [] t81434 = true := by
  decide +kernel
def t81433 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81433_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,6,0,0,9,4] [10] [] t81433 = true := by
  decide +kernel
def t45658 : CertTree := (.conflictDup 6 8 8 10)
theorem t45658_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,9,8,7,4] [] [] t45658 = true := by
  decide +kernel
def t45657 : CertTree := (.conflictDup 5 7 8 10)
theorem t45657_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,6,0,8,7,4] [] [] t45657 = true := by
  decide +kernel
def t45656 : CertTree := (.branch false t81505 [(2,t81506),(5,t81507),(7,t81508)])
theorem t45656_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,6,0,8,7,4] [] [] t45656 = true := by
  dsimp only [t45656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81505_ok,t81506_ok,t81507_ok,t81508_ok]
  decide +kernel
def t45655 : CertTree := (.conflictDup 1 3 9 11)
theorem t45655_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,6,0,8,7,4] [] [] t45655 = true := by
  decide +kernel
def t45654 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45654_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,0,8,7,4] [9] [] t45654 = true := by
  decide +kernel
def t45653 : CertTree := (.branch false t81501 [(2,t81502),(4,t81503),(5,t81504)])
theorem t45653_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,8,9,7,4] [] [] t45653 = true := by
  dsimp only [t45653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81501_ok,t81502_ok,t81503_ok,t81504_ok]
  decide +kernel
def t45652 : CertTree := (.branch false t81497 [(2,t81498),(4,t81499),(8,t81500)])
theorem t45652_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,6,8,0,7,4] [] [] t45652 = true := by
  dsimp only [t45652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81497_ok,t81498_ok,t81499_ok,t81500_ok]
  decide +kernel
def t45651 : CertTree := (.conflictDup 3 5 6 8)
theorem t45651_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,6,8,0,7,4] [] [] t45651 = true := by
  decide +kernel
def t45650 : CertTree := (.conflictDup 1 3 9 11)
theorem t45650_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,6,8,0,7,4] [] [] t45650 = true := by
  decide +kernel
def t45649 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45649_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,8,0,7,4] [9] [] t45649 = true := by
  decide +kernel
def t45648 : CertTree := (.branch false t81493 [(2,t81494),(4,t81495),(7,t81496)])
theorem t45648_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,0,9,7,4] [] [] t45648 = true := by
  dsimp only [t45648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81493_ok,t81494_ok,t81495_ok,t81496_ok]
  decide +kernel
def t45647 : CertTree := (.branch false t81489 [(2,t81490),(4,t81491),(8,t81492)])
theorem t45647_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,9,0,7,4] [] [] t45647 = true := by
  dsimp only [t45647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81489_ok,t81490_ok,t81491_ok,t81492_ok]
  decide +kernel
def t45646 : CertTree := (.conflictDup 3 5 5 7)
theorem t45646_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,6,0,0,7,4] [] [] t45646 = true := by
  decide +kernel
def t45645 : CertTree := (.conflictDup 1 3 9 11)
theorem t45645_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,6,0,0,7,4] [] [] t45645 = true := by
  decide +kernel
def t45644 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45644_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,0,0,7,4] [9] [] t45644 = true := by
  decide +kernel
def t45643 : CertTree := (.branch false t81485 [(2,t81486),(5,t81487),(7,t81488)])
theorem t45643_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,6,0,9,7,4] [] [] t45643 = true := by
  dsimp only [t45643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81485_ok,t81486_ok,t81487_ok,t81488_ok]
  decide +kernel
def t45642 : CertTree := (.branch false t81481 [(2,t81482),(5,t81483),(8,t81484)])
theorem t45642_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,6,9,0,7,4] [] [] t45642 = true := by
  dsimp only [t45642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81481_ok,t81482_ok,t81483_ok,t81484_ok]
  decide +kernel
def t45641 : CertTree := (.branch false t81477 [(2,t81478),(7,t81479),(8,t81480)])
theorem t45641_ok : checkTreeNode 12 85 10 [1,2,0,5,8,9,6,0,0,7,4] [] [] t45641 = true := by
  dsimp only [t45641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81477_ok,t81478_ok,t81479_ok,t81480_ok]
  decide +kernel
def t45640 : CertTree := (.conflictDup 1 3 9 11)
theorem t45640_ok : checkTreeNode 12 85 10 [1,2,9,5,8,0,6,0,0,7,4] [] [] t45640 = true := by
  decide +kernel
def t45639 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t45639_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,6,0,0,7,4] [9] [] t45639 = true := by
  decide +kernel
def t45638 : CertTree := (.conflictDup 6 8 8 10)
theorem t45638_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,9,7,8,4] [] [] t45638 = true := by
  decide +kernel
def t45637 : CertTree := (.conflictDup 5 7 8 10)
theorem t45637_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,6,0,7,8,4] [] [] t45637 = true := by
  decide +kernel
def t45636 : CertTree := (.branch false t81473 [(2,t81474),(5,t81475),(7,t81476)])
theorem t45636_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,6,0,7,8,4] [] [] t45636 = true := by
  dsimp only [t45636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81473_ok,t81474_ok,t81475_ok,t81476_ok]
  decide +kernel
def t45635 : CertTree := (.conflictDup 0 3 9 11)
theorem t45635_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,6,0,7,8,4] [] [] t45635 = true := by
  decide +kernel
def t45634 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45634_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,0,7,8,4] [9] [] t45634 = true := by
  decide +kernel
def t45633 : CertTree := (.branch false t81469 [(2,t81470),(4,t81471),(7,t81472)])
theorem t45633_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,0,7,9,4] [] [] t45633 = true := by
  dsimp only [t45633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81469_ok,t81470_ok,t81471_ok,t81472_ok]
  decide +kernel
def t45632 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45632_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,9,7,0,4] [] [] t45632 = true := by
  decide +kernel
def t45631 : CertTree := (.conflictDup 3 5 5 7)
theorem t45631_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,6,0,7,0,4] [] [] t45631 = true := by
  decide +kernel
def t45630 : CertTree := (.conflictDup 2 4 5 7)
theorem t45630_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,6,0,7,0,4] [] [] t45630 = true := by
  decide +kernel
def t45629 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t45629_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,0,7,0,4] [9] [] t45629 = true := by
  decide +kernel
def t45628 : CertTree := (.conflictDup 3 5 9 11)
theorem t45628_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,6,0,7,9,4] [] [] t45628 = true := by
  decide +kernel
def t45627 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t45627_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,6,9,7,0,4] [] [] t45627 = true := by
  decide +kernel
def t45626 : CertTree := (.branch false t81465 [(2,t81466),(7,t81467),(9,t81468)])
theorem t45626_ok : checkTreeNode 12 85 10 [1,2,0,5,8,9,6,0,7,0,4] [] [] t45626 = true := by
  dsimp only [t45626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81465_ok,t81466_ok,t81467_ok,t81468_ok]
  decide +kernel
def t45625 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t45625_ok : checkTreeNode 12 85 10 [1,2,9,5,8,0,6,0,7,0,4] [] [] t45625 = true := by
  decide +kernel
def t45624 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45624_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,6,0,7,0,4] [9] [] t45624 = true := by
  decide +kernel
def t45623 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t45623_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,7,9,8,4] [] [] t45623 = true := by
  decide +kernel
def t45622 : CertTree := (.branch false t81461 [(2,t81462),(4,t81463),(8,t81464)])
theorem t45622_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,6,7,0,8,4] [] [] t45622 = true := by
  dsimp only [t45622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81461_ok,t81462_ok,t81463_ok,t81464_ok]
  decide +kernel
def t45621 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45621_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,6,7,0,8,4] [] [] t45621 = true := by
  decide +kernel
def t45620 : CertTree := (.conflictDup 0 3 9 11)
theorem t45620_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,6,7,0,8,4] [] [] t45620 = true := by
  decide +kernel
def t45619 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45619_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,7,0,8,4] [9] [] t45619 = true := by
  decide +kernel
def t45618 : CertTree := (.conflictDup 6 8 9 11)
theorem t45618_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,7,0,9,4] [] [] t45618 = true := by
  decide +kernel
def t45617 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45617_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,7,9,0,4] [] [] t45617 = true := by
  decide +kernel
def t45616 : CertTree := (.conflictDup 3 5 5 7)
theorem t45616_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,6,7,0,0,4] [] [] t45616 = true := by
  decide +kernel
def t45615 : CertTree := (.conflictDup 2 4 5 7)
theorem t45615_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,6,7,0,0,4] [] [] t45615 = true := by
  decide +kernel
def t45614 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t45614_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,7,0,0,4] [9] [] t45614 = true := by
  decide +kernel
def t45613 : CertTree := (.branch false t81457 [(2,t81458),(4,t81459),(7,t81460)])
theorem t45613_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,0,9,8,4] [] [] t45613 = true := by
  dsimp only [t45613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81457_ok,t81458_ok,t81459_ok,t81460_ok]
  decide +kernel
def t45612 : CertTree := (.branch false t81453 [(2,t81454),(4,t81455),(8,t81456)])
theorem t45612_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,9,0,8,4] [] [] t45612 = true := by
  dsimp only [t45612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81453_ok,t81454_ok,t81455_ok,t81456_ok]
  decide +kernel
def t45611 : CertTree := (.branch false t81449 [(2,t81450),(7,t81451),(8,t81452)])
theorem t45611_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,6,0,0,8,4] [] [] t45611 = true := by
  dsimp only [t45611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81449_ok,t81450_ok,t81451_ok,t81452_ok]
  decide +kernel
def t45610 : CertTree := (.conflictDup 0 3 9 11)
theorem t45610_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,6,0,0,8,4] [] [] t45610 = true := by
  decide +kernel
def t45609 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45609_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,0,0,8,4] [9] [] t45609 = true := by
  decide +kernel
def t45608 : CertTree := (.conflictDup 5 7 9 11)
theorem t45608_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,0,8,9,4] [] [] t45608 = true := by
  decide +kernel
def t45607 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45607_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,9,8,0,4] [] [] t45607 = true := by
  decide +kernel
def t45606 : CertTree := (.branch false t81445 [(2,t81446),(7,t81447),(9,t81448)])
theorem t45606_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,6,0,8,0,4] [] [] t45606 = true := by
  dsimp only [t45606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81445_ok,t81446_ok,t81447_ok,t81448_ok]
  decide +kernel
def t45605 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t45605_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,6,0,8,0,4] [] [] t45605 = true := by
  decide +kernel
def t45604 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t45604_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,0,8,0,4] [9] [] t45604 = true := by
  decide +kernel
def t45603 : CertTree := (.conflictDup 5 7 9 11)
theorem t45603_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,8,0,9,4] [] [] t45603 = true := by
  decide +kernel
def t45602 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45602_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,8,9,0,4] [] [] t45602 = true := by
  decide +kernel
def t45601 : CertTree := (.conflictDup 3 5 6 8)
theorem t45601_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,6,8,0,0,4] [] [] t45601 = true := by
  decide +kernel
def t45600 : CertTree := (.conflictDup 2 4 6 8)
theorem t45600_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,6,8,0,0,4] [] [] t45600 = true := by
  decide +kernel
def t45599 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t45599_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,6,8,0,0,4] [9] [] t45599 = true := by
  decide +kernel
def t45598 : CertTree := (.branch false t81441 [(2,t81442),(5,t81443),(7,t81444)])
theorem t45598_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,6,0,8,9,4] [] [] t45598 = true := by
  dsimp only [t45598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81441_ok,t81442_ok,t81443_ok,t81444_ok]
  decide +kernel
def t45597 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t45597_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,6,9,8,0,4] [] [] t45597 = true := by
  decide +kernel
def t45596 : CertTree := (.branch false t81437 [(2,t81438),(7,t81439),(9,t81440)])
theorem t45596_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,6,0,8,0,4] [] [] t45596 = true := by
  dsimp only [t45596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81437_ok,t81438_ok,t81439_ok,t81440_ok]
  decide +kernel
def t45595 : CertTree := (.conflictDup 0 3 3 5)
theorem t45595_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,6,0,8,0,4] [] [] t45595 = true := by
  decide +kernel
def t45594 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45594_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,6,0,8,0,4] [9] [] t45594 = true := by
  decide +kernel
def t45593 : CertTree := (.branch false t81433 [(2,t81434),(7,t81435),(8,t81436)])
theorem t45593_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,6,0,0,9,4] [] [] t45593 = true := by
  dsimp only [t45593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81433_ok,t81434_ok,t81435_ok,t81436_ok]
  decide +kernel
def t45592 : CertTree := (.dual 9997 [(417,p 0xb96a4972d07128309414420834618830c2),(416,p 0xb96a4972907128308414420834618830c2)] [])
theorem t45592_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,6,0,9,0,4] [] [] t45592 = true := by
  decide +kernel
def t45591 : CertTree := (.conflictDup 4 6 6 8)
theorem t45591_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,6,9,0,0,4] [] [] t45591 = true := by
  decide +kernel
def t45590 : CertTree := (.conflictDup 2 4 5 7)
theorem t45590_ok : checkTreeNode 12 85 10 [1,2,9,5,7,8,6,0,0,0,4] [] [] t45590 = true := by
  decide +kernel
def t45589 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t45589_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,6,0,0,0,4] [9] [] t45589 = true := by
  decide +kernel
def t23252 : CertTree := (.branch false t45654 [(2,t45655),(4,t45656),(5,t45657),(7,t45658)])
theorem t23252_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,0,8,7,4] [] [] t23252 = true := by
  dsimp only [t23252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45654_ok,t45655_ok,t45656_ok,t45657_ok,t45658_ok]
  decide +kernel
def t23251 : CertTree := (.branch false t45649 [(2,t45650),(4,t45651),(5,t45652),(8,t45653)])
theorem t23251_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,8,0,7,4] [] [] t23251 = true := by
  dsimp only [t23251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45649_ok,t45650_ok,t45651_ok,t45652_ok,t45653_ok]
  decide +kernel
def t23250 : CertTree := (.branch false t45644 [(2,t45645),(4,t45646),(7,t45647),(8,t45648)])
theorem t23250_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,6,0,0,7,4] [] [] t23250 = true := by
  dsimp only [t23250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45644_ok,t45645_ok,t45646_ok,t45647_ok,t45648_ok]
  decide +kernel
def t23249 : CertTree := (.branch false t45639 [(2,t45640),(5,t45641),(7,t45642),(8,t45643)])
theorem t23249_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,6,0,0,7,4] [] [] t23249 = true := by
  dsimp only [t23249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45639_ok,t45640_ok,t45641_ok,t45642_ok,t45643_ok]
  decide +kernel
def t23248 : CertTree := (.conflictDup 0 3 9 11)
theorem t23248_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,6,0,0,7,4] [] [] t23248 = true := by
  decide +kernel
def t23247 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t23247_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,0,0,7,4] [8] [] t23247 = true := by
  decide +kernel
def t23246 : CertTree := (.branch false t45634 [(2,t45635),(4,t45636),(5,t45637),(7,t45638)])
theorem t23246_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,0,7,8,4] [] [] t23246 = true := by
  dsimp only [t23246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45634_ok,t45635_ok,t45636_ok,t45637_ok,t45638_ok]
  decide +kernel
def t23245 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23245_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,8,7,0,4] [] [] t23245 = true := by
  decide +kernel
def t23244 : CertTree := (.branch false t45629 [(2,t45630),(4,t45631),(7,t45632),(9,t45633)])
theorem t23244_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,6,0,7,0,4] [] [] t23244 = true := by
  dsimp only [t23244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45629_ok,t45630_ok,t45631_ok,t45632_ok,t45633_ok]
  decide +kernel
def t23243 : CertTree := (.branch false t45624 [(2,t45625),(5,t45626),(7,t45627),(9,t45628)])
theorem t23243_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,6,0,7,0,4] [] [] t23243 = true := by
  dsimp only [t23243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45624_ok,t45625_ok,t45626_ok,t45627_ok,t45628_ok]
  decide +kernel
def t23242 : CertTree := (.dual 10000 [(64,p 0x172d492e4a0e44f18a40c51852882942),(1019,p 0x5cb524b9283913c62902946),(63,p 0x5cb52499283913c62902946),(128,p 0x2e5a924c841c89e2948),(382,p 0x2e5a9244841c79a2948),(382,p 0x5a9421081a314a),(64,p 0x529421081a314a),(382,p 0x529421081a294a)] [])
theorem t23242_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,6,0,7,0,4] [] [] t23242 = true := by
  decide +kernel
def t23241 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t23241_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,0,7,0,4] [8] [] t23241 = true := by
  decide +kernel
def t23240 : CertTree := (.branch false t45619 [(2,t45620),(4,t45621),(5,t45622),(8,t45623)])
theorem t23240_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,7,0,8,4] [] [] t23240 = true := by
  dsimp only [t23240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45619_ok,t45620_ok,t45621_ok,t45622_ok,t45623_ok]
  decide +kernel
def t23239 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23239_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,7,8,0,4] [] [] t23239 = true := by
  decide +kernel
def t23238 : CertTree := (.branch false t45614 [(2,t45615),(4,t45616),(8,t45617),(9,t45618)])
theorem t23238_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,6,7,0,0,4] [] [] t23238 = true := by
  dsimp only [t23238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45614_ok,t45615_ok,t45616_ok,t45617_ok,t45618_ok]
  decide +kernel
def t23237 : CertTree := (.conflictDup 3 5 6 8)
theorem t23237_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,6,7,0,0,4] [] [] t23237 = true := by
  decide +kernel
def t23236 : CertTree := (.conflictDup 2 4 6 8)
theorem t23236_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,6,7,0,0,4] [] [] t23236 = true := by
  decide +kernel
def t23235 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t23235_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,7,0,0,4] [8] [] t23235 = true := by
  decide +kernel
def t23234 : CertTree := (.branch false t45609 [(2,t45610),(4,t45611),(7,t45612),(8,t45613)])
theorem t23234_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,6,0,0,8,4] [] [] t23234 = true := by
  dsimp only [t23234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45609_ok,t45610_ok,t45611_ok,t45612_ok,t45613_ok]
  decide +kernel
def t23233 : CertTree := (.branch false t45604 [(2,t45605),(4,t45606),(7,t45607),(9,t45608)])
theorem t23233_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,6,0,8,0,4] [] [] t23233 = true := by
  dsimp only [t23233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45604_ok,t45605_ok,t45606_ok,t45607_ok,t45608_ok]
  decide +kernel
def t23232 : CertTree := (.branch false t45599 [(2,t45600),(4,t45601),(8,t45602),(9,t45603)])
theorem t23232_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,6,8,0,0,4] [] [] t23232 = true := by
  dsimp only [t23232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45599_ok,t45600_ok,t45601_ok,t45602_ok,t45603_ok]
  decide +kernel
def t23231 : CertTree := (.conflictDup 3 5 5 7)
theorem t23231_ok : checkTreeNode 12 85 9 [1,2,0,5,8,7,6,0,0,0,4] [] [] t23231 = true := by
  decide +kernel
def t23230 : CertTree := (.conflictDup 2 4 5 7)
theorem t23230_ok : checkTreeNode 12 85 9 [1,2,8,5,0,7,6,0,0,0,4] [] [] t23230 = true := by
  decide +kernel
def t23229 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t23229_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,6,0,0,0,4] [8] [] t23229 = true := by
  decide +kernel
def t23228 : CertTree := (.conflictDup 3 5 9 11)
theorem t23228_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,6,0,0,8,4] [] [] t23228 = true := by
  decide +kernel
def t23227 : CertTree := (.branch false t45594 [(2,t45595),(5,t45596),(7,t45597),(9,t45598)])
theorem t23227_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,6,0,8,0,4] [] [] t23227 = true := by
  dsimp only [t23227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45594_ok,t45595_ok,t45596_ok,t45597_ok,t45598_ok]
  decide +kernel
def t23226 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23226_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,6,8,0,0,4] [] [] t23226 = true := by
  decide +kernel
def t23225 : CertTree := (.branch false t45589 [(2,t45590),(7,t45591),(8,t45592),(9,t45593)])
theorem t23225_ok : checkTreeNode 12 85 9 [1,2,0,5,7,8,6,0,0,0,4] [] [] t23225 = true := by
  dsimp only [t23225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45589_ok,t45590_ok,t45591_ok,t45592_ok,t45593_ok]
  decide +kernel
def t23224 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t23224_ok : checkTreeNode 12 85 9 [1,2,8,5,7,0,6,0,0,0,4] [] [] t23224 = true := by
  decide +kernel
def t23223 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t23223_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,6,0,0,0,4] [8] [] t23223 = true := by
  decide +kernel
def t11231 : CertTree := (.branch false t23247 [(2,t23248),(4,t23249),(5,t23250),(7,t23251),(8,t23252)])
theorem t11231_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,6,0,0,7,4] [] [] t11231 = true := by
  dsimp only [t11231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23247_ok,t23248_ok,t23249_ok,t23250_ok,t23251_ok,t23252_ok]
  decide +kernel
def t11230 : CertTree := (.branch false t23241 [(2,t23242),(4,t23243),(5,t23244),(7,t23245),(9,t23246)])
theorem t11230_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,6,0,7,0,4] [] [] t11230 = true := by
  dsimp only [t11230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23241_ok,t23242_ok,t23243_ok,t23244_ok,t23245_ok,t23246_ok]
  decide +kernel
def t11229 : CertTree := (.branch false t23235 [(2,t23236),(4,t23237),(5,t23238),(8,t23239),(9,t23240)])
theorem t11229_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,6,7,0,0,4] [] [] t11229 = true := by
  dsimp only [t11229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23235_ok,t23236_ok,t23237_ok,t23238_ok,t23239_ok,t23240_ok]
  decide +kernel
def t11228 : CertTree := (.branch false t23229 [(2,t23230),(4,t23231),(7,t23232),(8,t23233),(9,t23234)])
theorem t11228_ok : checkTreeNode 12 85 8 [1,2,0,5,0,7,6,0,0,0,4] [] [] t11228 = true := by
  dsimp only [t11228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23229_ok,t23230_ok,t23231_ok,t23232_ok,t23233_ok,t23234_ok]
  decide +kernel
def t11227 : CertTree := (.branch false t23223 [(2,t23224),(5,t23225),(7,t23226),(8,t23227),(9,t23228)])
theorem t11227_ok : checkTreeNode 12 85 8 [1,2,0,5,7,0,6,0,0,0,4] [] [] t11227 = true := by
  dsimp only [t11227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23223_ok,t23224_ok,t23225_ok,t23226_ok,t23227_ok,t23228_ok]
  decide +kernel
def t11226 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t11226_ok : checkTreeNode 12 85 8 [1,2,7,5,0,0,6,0,0,0,4] [] [] t11226 = true := by
  decide +kernel
def t11225 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t11225_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,6,0,0,0,4] [7] [] t11225 = true := by
  decide +kernel
def t4552 : CertTree := (.branch false t11225 [(2,t11226),(4,t11227),(5,t11228),(7,t11229),(8,t11230),(9,t11231)])
theorem t4552_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,6,0,0,0,4] [] [] t4552 = true := by
  dsimp only [t4552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11225_ok,t11226_ok,t11227_ok,t11228_ok,t11229_ok,t11230_ok,t11231_ok]
  decide +kernel
end Pure12L85
