import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207458 : CertTree := (.conflictDup 1 3 8 11)
theorem t207458_ok : checkTreeNode 12 85 15 [3,1,14,6,12,11,10,9,8,5,2] [] [] t207458 = true := by
  decide +kernel
def t207457 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207457_ok : checkTreeNode 12 85 15 [3,1,0,6,12,11,10,9,8,5,2] [14] [] t207457 = true := by
  decide +kernel
def t207456 : CertTree := (.conflictDup 1 3 8 11)
theorem t207456_ok : checkTreeNode 12 85 15 [3,1,14,6,11,9,12,10,8,5,2] [] [] t207456 = true := by
  decide +kernel
def t207455 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207455_ok : checkTreeNode 12 85 15 [3,1,0,6,11,9,12,10,8,5,2] [14] [] t207455 = true := by
  decide +kernel
def t200302 : CertTree := (.conflictDup 5 7 8 10)
theorem t200302_ok : checkTreeNode 12 85 14 [3,1,11,0,6,8,10,9,13,5,2] [] [] t200302 = true := by
  decide +kernel
def t200301 : CertTree := (.conflictDup 3 5 6 8)
theorem t200301_ok : checkTreeNode 12 85 14 [3,1,11,13,6,8,10,9,0,5,2] [] [] t200301 = true := by
  decide +kernel
def t200300 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200300_ok : checkTreeNode 12 85 14 [3,1,11,0,6,8,10,9,0,5,2] [13] [] t200300 = true := by
  decide +kernel
def t200299 : CertTree := (.conflictDup 4 7 7 9)
theorem t200299_ok : checkTreeNode 12 85 14 [3,1,11,0,6,8,9,10,13,5,2] [] [] t200299 = true := by
  decide +kernel
def t200298 : CertTree := (.conflictDup 3 5 6 8)
theorem t200298_ok : checkTreeNode 12 85 14 [3,1,11,13,6,8,9,10,0,5,2] [] [] t200298 = true := by
  decide +kernel
def t200297 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200297_ok : checkTreeNode 12 85 14 [3,1,11,0,6,8,9,10,0,5,2] [13] [] t200297 = true := by
  decide +kernel
def t200296 : CertTree := (.conflictDup 0 3 8 10)
theorem t200296_ok : checkTreeNode 12 85 14 [3,1,13,8,6,9,11,10,12,5,2] [] [] t200296 = true := by
  decide +kernel
def t200295 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200295_ok : checkTreeNode 12 85 14 [3,1,0,8,6,9,11,10,12,5,2] [13] [] t200295 = true := by
  decide +kernel
def t200294 : CertTree := (.branch false t207457 [(2,t207458)])
theorem t200294_ok : checkTreeNode 12 85 14 [3,1,0,6,12,11,10,9,8,5,2] [] [] t200294 = true := by
  dsimp only [t200294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207457_ok,t207458_ok]
  decide +kernel
def t200293 : CertTree := (.branch false t207455 [(2,t207456)])
theorem t200293_ok : checkTreeNode 12 85 14 [3,1,0,6,11,9,12,10,8,5,2] [] [] t200293 = true := by
  dsimp only [t200293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207455_ok,t207456_ok]
  decide +kernel
def t183585 : CertTree := (.conflictDup 6 8 8 11)
theorem t183585_ok : checkTreeNode 12 85 13 [3,1,0,11,6,8,10,9,12,5,2] [] [] t183585 = true := by
  decide +kernel
def t183584 : CertTree := (.conflictDup 0 4 5 8)
theorem t183584_ok : checkTreeNode 12 85 13 [3,1,12,11,6,8,10,9,0,5,2] [] [] t183584 = true := by
  decide +kernel
def t183583 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183583_ok : checkTreeNode 12 85 13 [3,1,0,11,6,8,10,9,0,5,2] [12] [] t183583 = true := by
  decide +kernel
def t183582 : CertTree := (.branch false t200300 [(3,t200301),(8,t200302)])
theorem t183582_ok : checkTreeNode 12 85 13 [3,1,11,0,6,8,10,9,0,5,2] [] [] t183582 = true := by
  dsimp only [t183582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200300_ok,t200301_ok,t200302_ok]
  decide +kernel
def t183581 : CertTree := (.conflictDup 5 7 8 11)
theorem t183581_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,11,9,12,5,2] [] [] t183581 = true := by
  decide +kernel
def t183580 : CertTree := (.conflictDup 2 5 5 8)
theorem t183580_ok : checkTreeNode 12 85 13 [3,1,12,10,6,8,11,9,0,5,2] [] [] t183580 = true := by
  decide +kernel
def t183579 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183579_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,11,9,0,5,2] [12] [] t183579 = true := by
  decide +kernel
def t183578 : CertTree := (.conflictDup 3 5 8 11)
theorem t183578_ok : checkTreeNode 12 85 13 [3,1,0,12,6,8,9,10,11,5,2] [] [] t183578 = true := by
  decide +kernel
def t183577 : CertTree := (.conflictDup 0 3 8 10)
theorem t183577_ok : checkTreeNode 12 85 13 [3,1,12,0,6,8,9,10,11,5,2] [] [] t183577 = true := by
  decide +kernel
def t183576 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183576_ok : checkTreeNode 12 85 13 [3,1,0,0,6,8,9,10,11,5,2] [12] [] t183576 = true := by
  decide +kernel
def t183575 : CertTree := (.branch false t200297 [(3,t200298),(8,t200299)])
theorem t183575_ok : checkTreeNode 12 85 13 [3,1,11,0,6,8,9,10,0,5,2] [] [] t183575 = true := by
  dsimp only [t183575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200297_ok,t200298_ok,t200299_ok]
  decide +kernel
def t183574 : CertTree := (.conflictDup 5 7 8 10)
theorem t183574_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,9,11,12,5,2] [] [] t183574 = true := by
  decide +kernel
def t183573 : CertTree := (.conflictDup 2 5 5 8)
theorem t183573_ok : checkTreeNode 12 85 13 [3,1,12,10,6,8,9,11,0,5,2] [] [] t183573 = true := by
  decide +kernel
def t183572 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183572_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,9,11,0,5,2] [12] [] t183572 = true := by
  decide +kernel
def t183571 : CertTree := (.conflictDup 4 7 7 10)
theorem t183571_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,12,10,11,5,2] [] [] t183571 = true := by
  decide +kernel
def t183570 : CertTree := (.conflictDup 0 3 8 10)
theorem t183570_ok : checkTreeNode 12 85 13 [3,1,12,9,6,8,0,10,11,5,2] [] [] t183570 = true := by
  decide +kernel
def t183569 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183569_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,0,10,11,5,2] [12] [] t183569 = true := by
  decide +kernel
def t183568 : CertTree := (.conflictDup 5 7 8 11)
theorem t183568_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,11,10,12,5,2] [] [] t183568 = true := by
  decide +kernel
def t183567 : CertTree := (.conflictDup 2 4 6 8)
theorem t183567_ok : checkTreeNode 12 85 13 [3,1,12,9,6,8,11,10,0,5,2] [] [] t183567 = true := by
  decide +kernel
def t183566 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183566_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,11,10,0,5,2] [12] [] t183566 = true := by
  decide +kernel
def t183565 : CertTree := (.conflictDup 3 6 7 9)
theorem t183565_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,10,11,12,5,2] [] [] t183565 = true := by
  decide +kernel
def t183564 : CertTree := (.conflictDup 2 4 6 8)
theorem t183564_ok : checkTreeNode 12 85 13 [3,1,12,9,6,8,10,11,0,5,2] [] [] t183564 = true := by
  decide +kernel
def t183563 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183563_ok : checkTreeNode 12 85 13 [3,1,0,9,6,8,10,11,0,5,2] [12] [] t183563 = true := by
  decide +kernel
def t183562 : CertTree := (.conflictDup 3 6 7 11)
theorem t183562_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,11,9,10,5,2] [] [] t183562 = true := by
  decide +kernel
def t183561 : CertTree := (.conflictDup 2 5 7 11)
theorem t183561_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,11,9,10,5,2] [] [] t183561 = true := by
  decide +kernel
def t183560 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183560_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,11,9,10,5,2] [12] [] t183560 = true := by
  decide +kernel
def t183559 : CertTree := (.conflictDup 4 6 8 11)
theorem t183559_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,10,9,11,5,2] [] [] t183559 = true := by
  decide +kernel
def t183558 : CertTree := (.conflictDup 0 3 8 10)
theorem t183558_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,10,9,11,5,2] [] [] t183558 = true := by
  decide +kernel
def t183557 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183557_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,10,9,11,5,2] [12] [] t183557 = true := by
  decide +kernel
def t183556 : CertTree := (.conflictDup 6 8 8 11)
theorem t183556_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,10,9,12,5,2] [] [] t183556 = true := by
  decide +kernel
def t183555 : CertTree := (.conflictDup 0 5 5 8)
theorem t183555_ok : checkTreeNode 12 85 13 [3,1,12,8,6,11,10,9,0,5,2] [] [] t183555 = true := by
  decide +kernel
def t183554 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183554_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,10,9,0,5,2] [12] [] t183554 = true := by
  decide +kernel
def t183553 : CertTree := (.conflictDup 5 7 7 9)
theorem t183553_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,11,9,12,5,2] [] [] t183553 = true := by
  decide +kernel
def t183552 : CertTree := (.conflictDup 2 4 6 8)
theorem t183552_ok : checkTreeNode 12 85 13 [3,1,12,8,6,10,11,9,0,5,2] [] [] t183552 = true := by
  decide +kernel
def t183551 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183551_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,11,9,0,5,2] [12] [] t183551 = true := by
  decide +kernel
def t183550 : CertTree := (.conflictDup 3 6 7 10)
theorem t183550_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,9,11,10,5,2] [] [] t183550 = true := by
  decide +kernel
def t183549 : CertTree := (.conflictDup 2 5 7 10)
theorem t183549_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,9,11,10,5,2] [] [] t183549 = true := by
  decide +kernel
def t183548 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183548_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,9,11,10,5,2] [12] [] t183548 = true := by
  decide +kernel
def t183547 : CertTree := (.conflictDup 4 6 8 11)
theorem t183547_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,9,10,11,5,2] [] [] t183547 = true := by
  decide +kernel
def t183546 : CertTree := (.conflictDup 0 3 8 10)
theorem t183546_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,9,10,11,5,2] [] [] t183546 = true := by
  decide +kernel
def t183545 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183545_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,9,10,11,5,2] [12] [] t183545 = true := by
  decide +kernel
def t183544 : CertTree := (.conflictDup 6 8 8 11)
theorem t183544_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,9,10,12,5,2] [] [] t183544 = true := by
  decide +kernel
def t183543 : CertTree := (.conflictDup 0 5 5 8)
theorem t183543_ok : checkTreeNode 12 85 13 [3,1,12,8,6,11,9,10,0,5,2] [] [] t183543 = true := by
  decide +kernel
def t183542 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183542_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,9,10,0,5,2] [12] [] t183542 = true := by
  decide +kernel
def t183541 : CertTree := (.conflictDup 5 7 8 11)
theorem t183541_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,9,11,12,5,2] [] [] t183541 = true := by
  decide +kernel
def t183540 : CertTree := (.conflictDup 2 4 6 8)
theorem t183540_ok : checkTreeNode 12 85 13 [3,1,12,8,6,10,9,11,0,5,2] [] [] t183540 = true := by
  decide +kernel
def t183539 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183539_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,9,11,0,5,2] [12] [] t183539 = true := by
  decide +kernel
def t183538 : CertTree := (.conflictDup 5 7 7 9)
theorem t183538_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,12,10,11,5,2] [] [] t183538 = true := by
  decide +kernel
def t183537 : CertTree := (.conflictDup 0 3 8 10)
theorem t183537_ok : checkTreeNode 12 85 13 [3,1,12,8,6,9,0,10,11,5,2] [] [] t183537 = true := by
  decide +kernel
def t183536 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183536_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,0,10,11,5,2] [12] [] t183536 = true := by
  decide +kernel
def t183535 : CertTree := (.branch false t200295 [(2,t200296)])
theorem t183535_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,11,10,12,5,2] [] [] t183535 = true := by
  dsimp only [t183535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200295_ok,t200296_ok]
  decide +kernel
def t183534 : CertTree := (.conflictDup 1 4 6 8)
theorem t183534_ok : checkTreeNode 12 85 13 [3,1,12,8,6,9,11,10,0,5,2] [] [] t183534 = true := by
  decide +kernel
def t183533 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183533_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,11,10,0,5,2] [12] [] t183533 = true := by
  decide +kernel
def t183532 : CertTree := (.conflictDup 3 6 7 9)
theorem t183532_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,10,12,11,5,2] [] [] t183532 = true := by
  decide +kernel
def t183531 : CertTree := (.conflictDup 0 3 8 10)
theorem t183531_ok : checkTreeNode 12 85 13 [3,1,12,8,6,9,10,0,11,5,2] [] [] t183531 = true := by
  decide +kernel
def t183530 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183530_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,10,0,11,5,2] [12] [] t183530 = true := by
  decide +kernel
def t183529 : CertTree := (.conflictDup 5 7 8 11)
theorem t183529_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,10,11,12,5,2] [] [] t183529 = true := by
  decide +kernel
def t183528 : CertTree := (.conflictDup 1 4 6 8)
theorem t183528_ok : checkTreeNode 12 85 13 [3,1,12,8,6,9,10,11,0,5,2] [] [] t183528 = true := by
  decide +kernel
def t183527 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183527_ok : checkTreeNode 12 85 13 [3,1,0,8,6,9,10,11,0,5,2] [12] [] t183527 = true := by
  decide +kernel
def t183526 : CertTree := (.advance 8 10 t200294)
theorem t183526_ok : checkTreeNode 12 85 13 [3,1,0,6,12,11,10,9,8,5,2] [] [] t183526 = true := by
  dsimp only [t183526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200294_ok]
  decide +kernel
def t183525 : CertTree := (.conflictDup 1 3 8 10)
theorem t183525_ok : checkTreeNode 12 85 13 [3,1,12,6,0,11,10,9,8,5,2] [] [] t183525 = true := by
  decide +kernel
def t183524 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183524_ok : checkTreeNode 12 85 13 [3,1,0,6,0,11,10,9,8,5,2] [12] [] t183524 = true := by
  decide +kernel
def t183523 : CertTree := (.conflictDup 4 6 7 10)
theorem t183523_ok : checkTreeNode 12 85 13 [3,1,0,6,12,10,11,9,8,5,2] [] [] t183523 = true := by
  decide +kernel
def t183522 : CertTree := (.conflictDup 1 3 8 10)
theorem t183522_ok : checkTreeNode 12 85 13 [3,1,12,6,0,10,11,9,8,5,2] [] [] t183522 = true := by
  decide +kernel
def t183521 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183521_ok : checkTreeNode 12 85 13 [3,1,0,6,0,10,11,9,8,5,2] [12] [] t183521 = true := by
  decide +kernel
def t183520 : CertTree := (.conflictDup 4 6 7 10)
theorem t183520_ok : checkTreeNode 12 85 13 [3,1,0,6,10,12,11,9,8,5,2] [] [] t183520 = true := by
  decide +kernel
def t183519 : CertTree := (.conflictDup 1 3 8 10)
theorem t183519_ok : checkTreeNode 12 85 13 [3,1,12,6,10,0,11,9,8,5,2] [] [] t183519 = true := by
  decide +kernel
def t183518 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183518_ok : checkTreeNode 12 85 13 [3,1,0,6,10,0,11,9,8,5,2] [12] [] t183518 = true := by
  decide +kernel
def t183517 : CertTree := (.conflictDup 4 6 6 8)
theorem t183517_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,12,9,8,5,2] [] [] t183517 = true := by
  decide +kernel
def t183516 : CertTree := (.conflictDup 1 3 8 10)
theorem t183516_ok : checkTreeNode 12 85 13 [3,1,12,6,10,11,0,9,8,5,2] [] [] t183516 = true := by
  decide +kernel
def t183515 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183515_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,0,9,8,5,2] [12] [] t183515 = true := by
  decide +kernel
def t183514 : CertTree := (.conflictDup 4 6 7 10)
theorem t183514_ok : checkTreeNode 12 85 13 [3,1,0,6,12,11,9,10,8,5,2] [] [] t183514 = true := by
  decide +kernel
def t183513 : CertTree := (.conflictDup 1 3 8 10)
theorem t183513_ok : checkTreeNode 12 85 13 [3,1,12,6,0,11,9,10,8,5,2] [] [] t183513 = true := by
  decide +kernel
def t183512 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183512_ok : checkTreeNode 12 85 13 [3,1,0,6,0,11,9,10,8,5,2] [12] [] t183512 = true := by
  decide +kernel
def t183511 : CertTree := (.conflictDup 4 6 7 10)
theorem t183511_ok : checkTreeNode 12 85 13 [3,1,0,6,11,12,9,10,8,5,2] [] [] t183511 = true := by
  decide +kernel
def t183510 : CertTree := (.conflictDup 1 3 8 10)
theorem t183510_ok : checkTreeNode 12 85 13 [3,1,12,6,11,0,9,10,8,5,2] [] [] t183510 = true := by
  decide +kernel
def t183509 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183509_ok : checkTreeNode 12 85 13 [3,1,0,6,11,0,9,10,8,5,2] [12] [] t183509 = true := by
  decide +kernel
def t183508 : CertTree := (.conflictDup 3 6 7 11)
theorem t183508_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,9,12,8,5,2] [] [] t183508 = true := by
  decide +kernel
def t183507 : CertTree := (.conflictDup 1 3 8 10)
theorem t183507_ok : checkTreeNode 12 85 13 [3,1,12,6,11,10,9,0,8,5,2] [] [] t183507 = true := by
  decide +kernel
def t183506 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183506_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,9,0,8,5,2] [12] [] t183506 = true := by
  decide +kernel
def t183505 : CertTree := (.conflictDup 3 6 6 9)
theorem t183505_ok : checkTreeNode 12 85 13 [3,1,0,6,10,12,9,11,8,5,2] [] [] t183505 = true := by
  decide +kernel
def t183504 : CertTree := (.conflictDup 1 3 8 10)
theorem t183504_ok : checkTreeNode 12 85 13 [3,1,12,6,10,0,9,11,8,5,2] [] [] t183504 = true := by
  decide +kernel
def t183503 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183503_ok : checkTreeNode 12 85 13 [3,1,0,6,10,0,9,11,8,5,2] [12] [] t183503 = true := by
  decide +kernel
def t183502 : CertTree := (.conflictDup 3 6 7 11)
theorem t183502_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,9,12,8,5,2] [] [] t183502 = true := by
  decide +kernel
def t183501 : CertTree := (.conflictDup 1 3 8 10)
theorem t183501_ok : checkTreeNode 12 85 13 [3,1,12,6,10,11,9,0,8,5,2] [] [] t183501 = true := by
  decide +kernel
def t183500 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183500_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,9,0,8,5,2] [12] [] t183500 = true := by
  decide +kernel
def t183499 : CertTree := (.conflictDup 3 5 7 9)
theorem t183499_ok : checkTreeNode 12 85 13 [3,1,0,6,12,9,11,10,8,5,2] [] [] t183499 = true := by
  decide +kernel
def t183498 : CertTree := (.conflictDup 1 3 8 10)
theorem t183498_ok : checkTreeNode 12 85 13 [3,1,12,6,0,9,11,10,8,5,2] [] [] t183498 = true := by
  decide +kernel
def t183497 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183497_ok : checkTreeNode 12 85 13 [3,1,0,6,0,9,11,10,8,5,2] [12] [] t183497 = true := by
  decide +kernel
def t183496 : CertTree := (.advance 8 10 t200293)
theorem t183496_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,12,10,8,5,2] [] [] t183496 = true := by
  dsimp only [t183496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200293_ok]
  decide +kernel
def t183495 : CertTree := (.conflictDup 1 3 8 10)
theorem t183495_ok : checkTreeNode 12 85 13 [3,1,12,6,11,9,0,10,8,5,2] [] [] t183495 = true := by
  decide +kernel
def t183494 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183494_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,0,10,8,5,2] [12] [] t183494 = true := by
  decide +kernel
def t183493 : CertTree := (.conflictDup 4 6 7 9)
theorem t183493_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,10,12,8,5,2] [] [] t183493 = true := by
  decide +kernel
def t183492 : CertTree := (.conflictDup 1 3 8 10)
theorem t183492_ok : checkTreeNode 12 85 13 [3,1,12,6,11,9,10,0,8,5,2] [] [] t183492 = true := by
  decide +kernel
def t183491 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183491_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,10,0,8,5,2] [12] [] t183491 = true := by
  decide +kernel
def t183490 : CertTree := (.conflictDup 3 6 7 10)
theorem t183490_ok : checkTreeNode 12 85 13 [3,1,0,6,10,9,11,12,8,5,2] [] [] t183490 = true := by
  decide +kernel
def t183489 : CertTree := (.conflictDup 1 3 8 10)
theorem t183489_ok : checkTreeNode 12 85 13 [3,1,12,6,10,9,11,0,8,5,2] [] [] t183489 = true := by
  decide +kernel
def t183488 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183488_ok : checkTreeNode 12 85 13 [3,1,0,6,10,9,11,0,8,5,2] [12] [] t183488 = true := by
  decide +kernel
def t153683 : CertTree := (.conflictDup 5 7 7 9)
theorem t153683_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,11,9,10,5,2] [] [] t153683 = true := by
  decide +kernel
def t153682 : CertTree := (.conflictDup 3 5 8 11)
theorem t153682_ok : checkTreeNode 12 85 12 [3,1,0,11,6,8,0,9,10,5,2] [] [] t153682 = true := by
  decide +kernel
def t153681 : CertTree := (.conflictDup 0 3 8 10)
theorem t153681_ok : checkTreeNode 12 85 12 [3,1,11,0,6,8,0,9,10,5,2] [] [] t153681 = true := by
  decide +kernel
def t153680 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t153680_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,0,9,10,5,2] [11] [] t153680 = true := by
  decide +kernel
def t153679 : CertTree := (.conflictDup 5 7 8 11)
theorem t153679_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,10,9,11,5,2] [] [] t153679 = true := by
  decide +kernel
def t153678 : CertTree := (.branch false t183583 [(2,t183584),(8,t183585)])
theorem t153678_ok : checkTreeNode 12 85 12 [3,1,0,11,6,8,10,9,0,5,2] [] [] t153678 = true := by
  dsimp only [t153678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183583_ok,t183584_ok,t183585_ok]
  decide +kernel
def t153677 : CertTree := (.advance 1 3 t183582)
theorem t153677_ok : checkTreeNode 12 85 12 [3,1,11,0,6,8,10,9,0,5,2] [] [] t153677 = true := by
  dsimp only [t153677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183582_ok]
  decide +kernel
def t153676 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153676_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,10,9,0,5,2] [11] [] t153676 = true := by
  decide +kernel
def t153675 : CertTree := (.conflictDup 3 5 8 10)
theorem t153675_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,0,9,11,5,2] [] [] t153675 = true := by
  decide +kernel
def t153674 : CertTree := (.branch false t183579 [(2,t183580),(8,t183581)])
theorem t153674_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,11,9,0,5,2] [] [] t153674 = true := by
  dsimp only [t153674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183579_ok,t183580_ok,t183581_ok]
  decide +kernel
def t153673 : CertTree := (.dual 2 [(2,p 0x94a439ce)] [])
theorem t153673_ok : checkTreeNode 12 85 12 [3,1,11,10,6,8,0,9,0,5,2] [] [] t153673 = true := by
  decide +kernel
def t153672 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153672_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,0,9,0,5,2] [11] [] t153672 = true := by
  decide +kernel
def t153671 : CertTree := (.branch false t183576 [(2,t183577),(3,t183578)])
theorem t153671_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,9,10,11,5,2] [] [] t153671 = true := by
  dsimp only [t153671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183576_ok,t183577_ok,t183578_ok]
  decide +kernel
def t153670 : CertTree := (.conflictDup 3 5 5 7)
theorem t153670_ok : checkTreeNode 12 85 12 [3,1,0,11,6,8,9,10,0,5,2] [] [] t153670 = true := by
  decide +kernel
def t153669 : CertTree := (.advance 1 3 t183575)
theorem t153669_ok : checkTreeNode 12 85 12 [3,1,11,0,6,8,9,10,0,5,2] [] [] t153669 = true := by
  dsimp only [t153669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183575_ok]
  decide +kernel
def t153668 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153668_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,9,10,0,5,2] [11] [] t153668 = true := by
  decide +kernel
def t153667 : CertTree := (.conflictDup 3 5 8 10)
theorem t153667_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,9,0,11,5,2] [] [] t153667 = true := by
  decide +kernel
def t153666 : CertTree := (.branch false t183572 [(2,t183573),(8,t183574)])
theorem t153666_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,9,11,0,5,2] [] [] t153666 = true := by
  dsimp only [t153666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183572_ok,t183573_ok,t183574_ok]
  decide +kernel
def t153665 : CertTree := (.dual 10001 [(1667,p 0x174c841c420c),(3333,p 0x264210)] [])
theorem t153665_ok : checkTreeNode 12 85 12 [3,1,11,10,6,8,9,0,0,5,2] [] [] t153665 = true := by
  decide +kernel
def t153664 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153664_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,9,0,0,5,2] [11] [] t153664 = true := by
  decide +kernel
def t153663 : CertTree := (.branch false t183569 [(2,t183570),(6,t183571)])
theorem t153663_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,0,10,11,5,2] [] [] t153663 = true := by
  dsimp only [t153663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183569_ok,t183570_ok,t183571_ok]
  decide +kernel
def t153662 : CertTree := (.branch false t183566 [(2,t183567),(8,t183568)])
theorem t153662_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,11,10,0,5,2] [] [] t153662 = true := by
  dsimp only [t153662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183566_ok,t183567_ok,t183568_ok]
  decide +kernel
def t153661 : CertTree := (.conflictDup 0 3 3 5)
theorem t153661_ok : checkTreeNode 12 85 12 [3,1,11,9,6,8,0,10,0,5,2] [] [] t153661 = true := by
  decide +kernel
def t153660 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153660_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,0,10,0,5,2] [11] [] t153660 = true := by
  decide +kernel
def t153659 : CertTree := (.conflictDup 5 7 8 11)
theorem t153659_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,10,0,11,5,2] [] [] t153659 = true := by
  decide +kernel
def t153658 : CertTree := (.branch false t183563 [(2,t183564),(8,t183565)])
theorem t153658_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,10,11,0,5,2] [] [] t153658 = true := by
  dsimp only [t153658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183563_ok,t183564_ok,t183565_ok]
  decide +kernel
def t153657 : CertTree := (.conflictDup 0 4 4 7)
theorem t153657_ok : checkTreeNode 12 85 12 [3,1,11,9,6,8,10,0,0,5,2] [] [] t153657 = true := by
  decide +kernel
def t153656 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153656_ok : checkTreeNode 12 85 12 [3,1,0,9,6,8,10,0,0,5,2] [11] [] t153656 = true := by
  decide +kernel
def t153655 : CertTree := (.branch false t183560 [(2,t183561),(5,t183562)])
theorem t153655_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,11,9,10,5,2] [] [] t153655 = true := by
  dsimp only [t153655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183560_ok,t183561_ok,t183562_ok]
  decide +kernel
def t153654 : CertTree := (.conflictDup 4 6 8 11)
theorem t153654_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,0,9,10,5,2] [] [] t153654 = true := by
  decide +kernel
def t153653 : CertTree := (.conflictDup 0 3 8 10)
theorem t153653_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,0,9,10,5,2] [] [] t153653 = true := by
  decide +kernel
def t153652 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153652_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,0,9,10,5,2] [11] [] t153652 = true := by
  decide +kernel
def t153651 : CertTree := (.branch false t183557 [(2,t183558),(5,t183559)])
theorem t153651_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,10,9,11,5,2] [] [] t153651 = true := by
  dsimp only [t153651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183557_ok,t183558_ok,t183559_ok]
  decide +kernel
def t153650 : CertTree := (.branch false t183554 [(2,t183555),(8,t183556)])
theorem t153650_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,10,9,0,5,2] [] [] t153650 = true := by
  dsimp only [t153650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183554_ok,t183555_ok,t183556_ok]
  decide +kernel
def t153649 : CertTree := (.conflictDup 2 4 6 8)
theorem t153649_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,10,9,0,5,2] [] [] t153649 = true := by
  decide +kernel
def t153648 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153648_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,10,9,0,5,2] [11] [] t153648 = true := by
  decide +kernel
def t153647 : CertTree := (.conflictDup 4 6 8 10)
theorem t153647_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,0,9,11,5,2] [] [] t153647 = true := by
  decide +kernel
def t153646 : CertTree := (.branch false t183551 [(2,t183552),(8,t183553)])
theorem t153646_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,11,9,0,5,2] [] [] t153646 = true := by
  dsimp only [t153646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183551_ok,t183552_ok,t183553_ok]
  decide +kernel
def t153645 : CertTree := (.dual 2 [(2,p 0x94a439ce)] [])
theorem t153645_ok : checkTreeNode 12 85 12 [3,1,11,8,6,10,0,9,0,5,2] [] [] t153645 = true := by
  decide +kernel
def t153644 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153644_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,0,9,0,5,2] [11] [] t153644 = true := by
  decide +kernel
def t153643 : CertTree := (.branch false t183548 [(2,t183549),(5,t183550)])
theorem t153643_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,9,11,10,5,2] [] [] t153643 = true := by
  dsimp only [t153643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183548_ok,t183549_ok,t183550_ok]
  decide +kernel
def t153642 : CertTree := (.conflictDup 4 6 8 11)
theorem t153642_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,9,0,10,5,2] [] [] t153642 = true := by
  decide +kernel
def t153641 : CertTree := (.conflictDup 0 3 8 10)
theorem t153641_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,9,0,10,5,2] [] [] t153641 = true := by
  decide +kernel
def t153640 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153640_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,9,0,10,5,2] [11] [] t153640 = true := by
  decide +kernel
def t153639 : CertTree := (.branch false t183545 [(2,t183546),(5,t183547)])
theorem t153639_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,9,10,11,5,2] [] [] t153639 = true := by
  dsimp only [t153639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183545_ok,t183546_ok,t183547_ok]
  decide +kernel
def t153638 : CertTree := (.branch false t183542 [(2,t183543),(8,t183544)])
theorem t153638_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,9,10,0,5,2] [] [] t153638 = true := by
  dsimp only [t153638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183542_ok,t183543_ok,t183544_ok]
  decide +kernel
def t153637 : CertTree := (.conflictDup 2 4 6 8)
theorem t153637_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,9,10,0,5,2] [] [] t153637 = true := by
  decide +kernel
def t153636 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153636_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,9,10,0,5,2] [11] [] t153636 = true := by
  decide +kernel
def t153635 : CertTree := (.conflictDup 4 6 8 10)
theorem t153635_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,9,0,11,5,2] [] [] t153635 = true := by
  decide +kernel
def t153634 : CertTree := (.branch false t183539 [(2,t183540),(8,t183541)])
theorem t153634_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,9,11,0,5,2] [] [] t153634 = true := by
  dsimp only [t153634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183539_ok,t183540_ok,t183541_ok]
  decide +kernel
def t153633 : CertTree := (.conflictDup 2 4 5 7)
theorem t153633_ok : checkTreeNode 12 85 12 [3,1,11,8,6,10,9,0,0,5,2] [] [] t153633 = true := by
  decide +kernel
def t153632 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153632_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,9,0,0,5,2] [11] [] t153632 = true := by
  decide +kernel
def t153631 : CertTree := (.branch false t183536 [(2,t183537),(6,t183538)])
theorem t153631_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,0,10,11,5,2] [] [] t153631 = true := by
  dsimp only [t153631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183536_ok,t183537_ok,t183538_ok]
  decide +kernel
def t153630 : CertTree := (.branch false t183533 [(2,t183534),(8,t183535)])
theorem t153630_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,11,10,0,5,2] [] [] t153630 = true := by
  dsimp only [t153630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183533_ok,t183534_ok,t183535_ok]
  decide +kernel
def t153629 : CertTree := (.conflictDup 0 3 4 6)
theorem t153629_ok : checkTreeNode 12 85 12 [3,1,11,8,6,9,0,10,0,5,2] [] [] t153629 = true := by
  decide +kernel
def t153628 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153628_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,0,10,0,5,2] [11] [] t153628 = true := by
  decide +kernel
def t153627 : CertTree := (.branch false t183530 [(2,t183531),(7,t183532)])
theorem t153627_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,10,0,11,5,2] [] [] t153627 = true := by
  dsimp only [t153627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183530_ok,t183531_ok,t183532_ok]
  decide +kernel
def t153626 : CertTree := (.branch false t183527 [(2,t183528),(8,t183529)])
theorem t153626_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,10,11,0,5,2] [] [] t153626 = true := by
  dsimp only [t153626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183527_ok,t183528_ok,t183529_ok]
  decide +kernel
def t153625 : CertTree := (.conflictDup 2 4 5 7)
theorem t153625_ok : checkTreeNode 12 85 12 [3,1,11,8,6,9,10,0,0,5,2] [] [] t153625 = true := by
  decide +kernel
def t153624 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t153624_ok : checkTreeNode 12 85 12 [3,1,0,8,6,9,10,0,0,5,2] [11] [] t153624 = true := by
  decide +kernel
def t153623 : CertTree := (.branch false t183524 [(2,t183525),(4,t183526)])
theorem t153623_ok : checkTreeNode 12 85 12 [3,1,0,6,0,11,10,9,8,5,2] [] [] t153623 = true := by
  dsimp only [t153623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183524_ok,t183525_ok,t183526_ok]
  decide +kernel
def t153622 : CertTree := (.conflictDup 3 5 7 9)
theorem t153622_ok : checkTreeNode 12 85 12 [3,1,0,6,11,0,10,9,8,5,2] [] [] t153622 = true := by
  decide +kernel
def t153621 : CertTree := (.conflictDup 0 3 8 11)
theorem t153621_ok : checkTreeNode 12 85 12 [3,1,11,6,0,0,10,9,8,5,2] [] [] t153621 = true := by
  decide +kernel
def t153620 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t153620_ok : checkTreeNode 12 85 12 [3,1,0,6,0,0,10,9,8,5,2] [11] [] t153620 = true := by
  decide +kernel
def t153619 : CertTree := (.branch false t183521 [(2,t183522),(4,t183523)])
theorem t153619_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,11,9,8,5,2] [] [] t153619 = true := by
  dsimp only [t153619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183521_ok,t183522_ok,t183523_ok]
  decide +kernel
def t153618 : CertTree := (.conflictDup 3 5 7 9)
theorem t153618_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,0,9,8,5,2] [] [] t153618 = true := by
  decide +kernel
def t153617 : CertTree := (.conflictDup 0 3 8 11)
theorem t153617_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,0,9,8,5,2] [] [] t153617 = true := by
  decide +kernel
def t153616 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153616_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,0,9,8,5,2] [11] [] t153616 = true := by
  decide +kernel
def t153615 : CertTree := (.branch false t183518 [(2,t183519),(5,t183520)])
theorem t153615_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,11,9,8,5,2] [] [] t153615 = true := by
  dsimp only [t153615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183518_ok,t183519_ok,t183520_ok]
  decide +kernel
def t153614 : CertTree := (.branch false t183515 [(2,t183516),(6,t183517)])
theorem t153614_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,0,9,8,5,2] [] [] t153614 = true := by
  dsimp only [t153614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183515_ok,t183516_ok,t183517_ok]
  decide +kernel
def t153613 : CertTree := (.conflictDup 0 3 8 11)
theorem t153613_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,0,9,8,5,2] [] [] t153613 = true := by
  decide +kernel
def t153612 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153612_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,0,9,8,5,2] [11] [] t153612 = true := by
  decide +kernel
def t153611 : CertTree := (.branch false t183512 [(2,t183513),(4,t183514)])
theorem t153611_ok : checkTreeNode 12 85 12 [3,1,0,6,0,11,9,10,8,5,2] [] [] t153611 = true := by
  dsimp only [t153611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183512_ok,t183513_ok,t183514_ok]
  decide +kernel
def t153610 : CertTree := (.branch false t183509 [(2,t183510),(5,t183511)])
theorem t153610_ok : checkTreeNode 12 85 12 [3,1,0,6,11,0,9,10,8,5,2] [] [] t153610 = true := by
  dsimp only [t153610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183509_ok,t183510_ok,t183511_ok]
  decide +kernel
def t153609 : CertTree := (.conflictDup 0 3 8 11)
theorem t153609_ok : checkTreeNode 12 85 12 [3,1,11,6,0,0,9,10,8,5,2] [] [] t153609 = true := by
  decide +kernel
def t153608 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t153608_ok : checkTreeNode 12 85 12 [3,1,0,6,0,0,9,10,8,5,2] [11] [] t153608 = true := by
  decide +kernel
def t153607 : CertTree := (.conflictDup 5 7 7 9)
theorem t153607_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,9,11,8,5,2] [] [] t153607 = true := by
  decide +kernel
def t153606 : CertTree := (.branch false t183506 [(2,t183507),(7,t183508)])
theorem t153606_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,9,0,8,5,2] [] [] t153606 = true := by
  dsimp only [t153606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183506_ok,t183507_ok,t183508_ok]
  decide +kernel
def t153605 : CertTree := (.conflictDup 0 3 8 11)
theorem t153605_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,9,0,8,5,2] [] [] t153605 = true := by
  decide +kernel
def t153604 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153604_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,9,0,8,5,2] [11] [] t153604 = true := by
  decide +kernel
def t153603 : CertTree := (.branch false t183503 [(2,t183504),(5,t183505)])
theorem t153603_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,9,11,8,5,2] [] [] t153603 = true := by
  dsimp only [t153603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183503_ok,t183504_ok,t183505_ok]
  decide +kernel
def t153602 : CertTree := (.branch false t183500 [(2,t183501),(7,t183502)])
theorem t153602_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,9,0,8,5,2] [] [] t153602 = true := by
  dsimp only [t153602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183500_ok,t183501_ok,t183502_ok]
  decide +kernel
def t153601 : CertTree := (.conflictDup 0 3 8 11)
theorem t153601_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,9,0,8,5,2] [] [] t153601 = true := by
  decide +kernel
def t153600 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153600_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,9,0,8,5,2] [11] [] t153600 = true := by
  decide +kernel
def t153599 : CertTree := (.branch false t183497 [(2,t183498),(4,t183499)])
theorem t153599_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,11,10,8,5,2] [] [] t153599 = true := by
  dsimp only [t153599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183497_ok,t183498_ok,t183499_ok]
  decide +kernel
def t153598 : CertTree := (.branch false t183494 [(2,t183495),(6,t183496)])
theorem t153598_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,0,10,8,5,2] [] [] t153598 = true := by
  dsimp only [t153598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183494_ok,t183495_ok,t183496_ok]
  decide +kernel
def t153597 : CertTree := (.conflictDup 0 3 8 11)
theorem t153597_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,0,10,8,5,2] [] [] t153597 = true := by
  decide +kernel
def t153596 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153596_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,0,10,8,5,2] [11] [] t153596 = true := by
  decide +kernel
def t153595 : CertTree := (.conflictDup 5 7 7 9)
theorem t153595_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,10,11,8,5,2] [] [] t153595 = true := by
  decide +kernel
def t153594 : CertTree := (.branch false t183491 [(2,t183492),(7,t183493)])
theorem t153594_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,10,0,8,5,2] [] [] t153594 = true := by
  dsimp only [t153594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183491_ok,t183492_ok,t183493_ok]
  decide +kernel
def t153593 : CertTree := (.conflictDup 0 3 8 11)
theorem t153593_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,10,0,8,5,2] [] [] t153593 = true := by
  decide +kernel
def t153592 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153592_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,10,0,8,5,2] [11] [] t153592 = true := by
  decide +kernel
def t153591 : CertTree := (.conflictDup 4 6 7 9)
theorem t153591_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,0,11,8,5,2] [] [] t153591 = true := by
  decide +kernel
def t153590 : CertTree := (.branch false t183488 [(2,t183489),(7,t183490)])
theorem t153590_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,11,0,8,5,2] [] [] t153590 = true := by
  dsimp only [t153590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183488_ok,t183489_ok,t183490_ok]
  decide +kernel
def t153589 : CertTree := (.conflictDup 0 3 8 11)
theorem t153589_ok : checkTreeNode 12 85 12 [3,1,11,6,10,9,0,0,8,5,2] [] [] t153589 = true := by
  decide +kernel
def t153588 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t153588_ok : checkTreeNode 12 85 12 [3,1,0,6,10,9,0,0,8,5,2] [11] [] t153588 = true := by
  decide +kernel
def t114049 : CertTree := (.branch false t153680 [(2,t153681),(3,t153682),(6,t153683)])
theorem t114049_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,0,9,10,5,2] [] [] t114049 = true := by
  dsimp only [t114049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153680_ok,t153681_ok,t153682_ok,t153683_ok]
  decide +kernel
def t114048 : CertTree := (.branch false t153676 [(2,t153677),(3,t153678),(8,t153679)])
theorem t114048_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,10,9,0,5,2] [] [] t114048 = true := by
  dsimp only [t114048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153676_ok,t153677_ok,t153678_ok,t153679_ok]
  decide +kernel
def t114047 : CertTree := (.branch false t153672 [(2,t153673),(6,t153674),(8,t153675)])
theorem t114047_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,0,9,0,5,2] [] [] t114047 = true := by
  dsimp only [t114047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153672_ok,t153673_ok,t153674_ok,t153675_ok]
  decide +kernel
def t114046 : CertTree := (.conflictDup 0 3 4 6)
theorem t114046_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,0,9,0,5,2] [] [] t114046 = true := by
  decide +kernel
def t114045 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114045_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,0,9,0,5,2] [10] [] t114045 = true := by
  decide +kernel
def t114044 : CertTree := (.conflictDup 5 7 8 11)
theorem t114044_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,9,0,10,5,2] [] [] t114044 = true := by
  decide +kernel
def t114043 : CertTree := (.branch false t153668 [(2,t153669),(3,t153670),(8,t153671)])
theorem t114043_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,9,10,0,5,2] [] [] t114043 = true := by
  dsimp only [t114043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153668_ok,t153669_ok,t153670_ok,t153671_ok]
  decide +kernel
def t114042 : CertTree := (.branch false t153664 [(2,t153665),(7,t153666),(8,t153667)])
theorem t114042_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,9,0,0,5,2] [] [] t114042 = true := by
  dsimp only [t114042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153664_ok,t153665_ok,t153666_ok,t153667_ok]
  decide +kernel
def t114041 : CertTree := (.conflictDup 0 3 4 6)
theorem t114041_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,9,0,0,5,2] [] [] t114041 = true := by
  decide +kernel
def t114040 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t114040_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,9,0,0,5,2] [10] [] t114040 = true := by
  decide +kernel
def t114039 : CertTree := (.conflictDup 3 5 8 10)
theorem t114039_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,0,10,5,2] [] [] t114039 = true := by
  decide +kernel
def t114038 : CertTree := (.branch false t153660 [(2,t153661),(6,t153662),(8,t153663)])
theorem t114038_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,10,0,5,2] [] [] t114038 = true := by
  dsimp only [t114038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153660_ok,t153661_ok,t153662_ok,t153663_ok]
  decide +kernel
def t114037 : CertTree := (.branch false t153656 [(2,t153657),(7,t153658),(8,t153659)])
theorem t114037_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,10,0,0,5,2] [] [] t114037 = true := by
  dsimp only [t114037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153656_ok,t153657_ok,t153658_ok,t153659_ok]
  decide +kernel
def t114036 : CertTree := (.conflictDup 0 3 4 6)
theorem t114036_ok : checkTreeNode 12 85 11 [3,1,10,9,6,8,0,0,0,5,2] [] [] t114036 = true := by
  decide +kernel
def t114035 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t114035_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,0,0,0,5,2] [10] [] t114035 = true := by
  decide +kernel
def t114034 : CertTree := (.branch false t153652 [(2,t153653),(5,t153654),(6,t153655)])
theorem t114034_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,0,9,10,5,2] [] [] t114034 = true := by
  dsimp only [t114034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153652_ok,t153653_ok,t153654_ok,t153655_ok]
  decide +kernel
def t114033 : CertTree := (.branch false t153648 [(2,t153649),(5,t153650),(8,t153651)])
theorem t114033_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,10,9,0,5,2] [] [] t114033 = true := by
  dsimp only [t114033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153648_ok,t153649_ok,t153650_ok,t153651_ok]
  decide +kernel
def t114032 : CertTree := (.branch false t153644 [(2,t153645),(6,t153646),(8,t153647)])
theorem t114032_ok : checkTreeNode 12 85 11 [3,1,0,8,6,10,0,9,0,5,2] [] [] t114032 = true := by
  dsimp only [t114032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153644_ok,t153645_ok,t153646_ok,t153647_ok]
  decide +kernel
def t114031 : CertTree := (.conflictDup 0 3 3 5)
theorem t114031_ok : checkTreeNode 12 85 11 [3,1,10,8,6,0,0,9,0,5,2] [] [] t114031 = true := by
  decide +kernel
def t114030 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114030_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,0,9,0,5,2] [10] [] t114030 = true := by
  decide +kernel
def t114029 : CertTree := (.branch false t153640 [(2,t153641),(5,t153642),(7,t153643)])
theorem t114029_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,9,0,10,5,2] [] [] t114029 = true := by
  dsimp only [t114029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153640_ok,t153641_ok,t153642_ok,t153643_ok]
  decide +kernel
def t114028 : CertTree := (.branch false t153636 [(2,t153637),(5,t153638),(8,t153639)])
theorem t114028_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,9,10,0,5,2] [] [] t114028 = true := by
  dsimp only [t114028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153636_ok,t153637_ok,t153638_ok,t153639_ok]
  decide +kernel
def t114027 : CertTree := (.branch false t153632 [(2,t153633),(7,t153634),(8,t153635)])
theorem t114027_ok : checkTreeNode 12 85 11 [3,1,0,8,6,10,9,0,0,5,2] [] [] t114027 = true := by
  dsimp only [t114027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153632_ok,t153633_ok,t153634_ok,t153635_ok]
  decide +kernel
def t114026 : CertTree := (.conflictDup 0 3 3 5)
theorem t114026_ok : checkTreeNode 12 85 11 [3,1,10,8,6,0,9,0,0,5,2] [] [] t114026 = true := by
  decide +kernel
def t114025 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t114025_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,9,0,0,5,2] [10] [] t114025 = true := by
  decide +kernel
def t114024 : CertTree := (.conflictDup 4 6 8 10)
theorem t114024_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,0,10,5,2] [] [] t114024 = true := by
  decide +kernel
def t114023 : CertTree := (.branch false t153628 [(2,t153629),(6,t153630),(8,t153631)])
theorem t114023_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,10,0,5,2] [] [] t114023 = true := by
  dsimp only [t114023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153628_ok,t153629_ok,t153630_ok,t153631_ok]
  decide +kernel
def t114022 : CertTree := (.branch false t153624 [(2,t153625),(7,t153626),(8,t153627)])
theorem t114022_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,10,0,0,5,2] [] [] t114022 = true := by
  dsimp only [t114022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153624_ok,t153625_ok,t153626_ok,t153627_ok]
  decide +kernel
def t114021 : CertTree := (.conflictDup 0 3 3 5)
theorem t114021_ok : checkTreeNode 12 85 11 [3,1,10,8,6,9,0,0,0,5,2] [] [] t114021 = true := by
  decide +kernel
def t114020 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t114020_ok : checkTreeNode 12 85 11 [3,1,0,8,6,9,0,0,0,5,2] [10] [] t114020 = true := by
  decide +kernel
def t114019 : CertTree := (.branch false t153620 [(2,t153621),(4,t153622),(5,t153623)])
theorem t114019_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,10,9,8,5,2] [] [] t114019 = true := by
  dsimp only [t114019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153620_ok,t153621_ok,t153622_ok,t153623_ok]
  decide +kernel
def t114018 : CertTree := (.branch false t153616 [(2,t153617),(4,t153618),(6,t153619)])
theorem t114018_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,0,9,8,5,2] [] [] t114018 = true := by
  dsimp only [t114018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153616_ok,t153617_ok,t153618_ok,t153619_ok]
  decide +kernel
def t114017 : CertTree := (.branch false t153612 [(2,t153613),(5,t153614),(6,t153615)])
theorem t114017_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,0,9,8,5,2] [] [] t114017 = true := by
  dsimp only [t114017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153612_ok,t153613_ok,t153614_ok,t153615_ok]
  decide +kernel
def t114016 : CertTree := (.conflictDup 1 4 7 9)
theorem t114016_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,0,9,8,5,2] [] [] t114016 = true := by
  decide +kernel
def t114015 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t114015_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,0,9,8,5,2] [10] [] t114015 = true := by
  decide +kernel
def t114014 : CertTree := (.branch false t153608 [(2,t153609),(4,t153610),(5,t153611)])
theorem t114014_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,9,10,8,5,2] [] [] t114014 = true := by
  dsimp only [t114014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153608_ok,t153609_ok,t153610_ok,t153611_ok]
  decide +kernel
def t114013 : CertTree := (.branch false t153604 [(2,t153605),(4,t153606),(7,t153607)])
theorem t114013_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,9,0,8,5,2] [] [] t114013 = true := by
  dsimp only [t114013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153604_ok,t153605_ok,t153606_ok,t153607_ok]
  decide +kernel
def t114012 : CertTree := (.branch false t153600 [(2,t153601),(5,t153602),(7,t153603)])
theorem t114012_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,9,0,8,5,2] [] [] t114012 = true := by
  dsimp only [t114012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153600_ok,t153601_ok,t153602_ok,t153603_ok]
  decide +kernel
def t114011 : CertTree := (.dual 5 [(1,p 0xa4a07962948),(3,p 0x1a294a)] [])
theorem t114011_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,9,0,8,5,2] [] [] t114011 = true := by
  decide +kernel
def t114010 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114010_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,9,0,8,5,2] [10] [] t114010 = true := by
  decide +kernel
def t114009 : CertTree := (.branch false t153596 [(2,t153597),(4,t153598),(6,t153599)])
theorem t114009_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,0,10,8,5,2] [] [] t114009 = true := by
  dsimp only [t114009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153596_ok,t153597_ok,t153598_ok,t153599_ok]
  decide +kernel
def t114008 : CertTree := (.branch false t153592 [(2,t153593),(4,t153594),(7,t153595)])
theorem t114008_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,10,0,8,5,2] [] [] t114008 = true := by
  dsimp only [t114008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153592_ok,t153593_ok,t153594_ok,t153595_ok]
  decide +kernel
def t114007 : CertTree := (.branch false t153588 [(2,t153589),(6,t153590),(7,t153591)])
theorem t114007_ok : checkTreeNode 12 85 11 [3,1,0,6,10,9,0,0,8,5,2] [] [] t114007 = true := by
  dsimp only [t114007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153588_ok,t153589_ok,t153590_ok,t153591_ok]
  decide +kernel
def t114006 : CertTree := (.dual 2 [(2,p 0x2239ce)] [])
theorem t114006_ok : checkTreeNode 12 85 11 [3,1,10,6,0,9,0,0,8,5,2] [] [] t114006 = true := by
  decide +kernel
def t114005 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114005_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,0,0,8,5,2] [10] [] t114005 = true := by
  decide +kernel
def t75085 : CertTree := (.conflictDup 4 6 8 10)
theorem t75085_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,0,9,5,2] [] [] t75085 = true := by
  decide +kernel
def t75084 : CertTree := (.branch false t114045 [(2,t114046),(3,t114047),(6,t114048),(8,t114049)])
theorem t75084_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,9,0,5,2] [] [] t75084 = true := by
  dsimp only [t75084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114045_ok,t114046_ok,t114047_ok,t114048_ok,t114049_ok]
  decide +kernel
def t75083 : CertTree := (.branch false t114040 [(2,t114041),(3,t114042),(7,t114043),(8,t114044)])
theorem t75083_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,9,0,0,5,2] [] [] t75083 = true := by
  dsimp only [t75083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114040_ok,t114041_ok,t114042_ok,t114043_ok,t114044_ok]
  decide +kernel
def t75082 : CertTree := (.branch false t114035 [(2,t114036),(6,t114037),(7,t114038),(8,t114039)])
theorem t75082_ok : checkTreeNode 12 85 10 [3,1,0,9,6,8,0,0,0,5,2] [] [] t75082 = true := by
  dsimp only [t75082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114035_ok,t114036_ok,t114037_ok,t114038_ok,t114039_ok]
  decide +kernel
def t75081 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t75081_ok : checkTreeNode 12 85 10 [3,1,9,0,6,8,0,0,0,5,2] [] [] t75081 = true := by
  decide +kernel
def t75080 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t75080_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,0,0,0,5,2] [9] [] t75080 = true := by
  decide +kernel
def t75079 : CertTree := (.conflictDup 3 5 8 10)
theorem t75079_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,0,9,5,2] [] [] t75079 = true := by
  decide +kernel
def t75078 : CertTree := (.branch false t114030 [(2,t114031),(5,t114032),(6,t114033),(8,t114034)])
theorem t75078_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,9,0,5,2] [] [] t75078 = true := by
  dsimp only [t75078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114030_ok,t114031_ok,t114032_ok,t114033_ok,t114034_ok]
  decide +kernel
def t75077 : CertTree := (.branch false t114025 [(2,t114026),(5,t114027),(7,t114028),(8,t114029)])
theorem t75077_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,9,0,0,5,2] [] [] t75077 = true := by
  dsimp only [t75077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114025_ok,t114026_ok,t114027_ok,t114028_ok,t114029_ok]
  decide +kernel
def t75076 : CertTree := (.branch false t114020 [(2,t114021),(6,t114022),(7,t114023),(8,t114024)])
theorem t75076_ok : checkTreeNode 12 85 10 [3,1,0,8,6,9,0,0,0,5,2] [] [] t75076 = true := by
  dsimp only [t75076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114020_ok,t114021_ok,t114022_ok,t114023_ok,t114024_ok]
  decide +kernel
def t75075 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t75075_ok : checkTreeNode 12 85 10 [3,1,9,8,6,0,0,0,0,5,2] [] [] t75075 = true := by
  decide +kernel
def t75074 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t75074_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,0,0,0,5,2] [9] [] t75074 = true := by
  decide +kernel
def t75073 : CertTree := (.branch false t114015 [(2,t114016),(4,t114017),(5,t114018),(6,t114019)])
theorem t75073_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,0,9,8,5,2] [] [] t75073 = true := by
  dsimp only [t75073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114015_ok,t114016_ok,t114017_ok,t114018_ok,t114019_ok]
  decide +kernel
def t75072 : CertTree := (.branch false t114010 [(2,t114011),(4,t114012),(5,t114013),(7,t114014)])
theorem t75072_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,9,0,8,5,2] [] [] t75072 = true := by
  dsimp only [t75072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114010_ok,t114011_ok,t114012_ok,t114013_ok,t114014_ok]
  decide +kernel
def t75071 : CertTree := (.branch false t114005 [(2,t114006),(4,t114007),(6,t114008),(7,t114009)])
theorem t75071_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,0,0,8,5,2] [] [] t75071 = true := by
  dsimp only [t75071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114005_ok,t114006_ok,t114007_ok,t114008_ok,t114009_ok]
  decide +kernel
def t75070 : CertTree := (.conflictDup 3 5 8 11)
theorem t75070_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,0,0,8,5,2] [] [] t75070 = true := by
  decide +kernel
def t75069 : CertTree := (.conflictDup 2 4 8 11)
theorem t75069_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,0,0,8,5,2] [] [] t75069 = true := by
  decide +kernel
def t75068 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t75068_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,0,0,8,5,2] [9] [] t75068 = true := by
  decide +kernel
def t40387 : CertTree := (.branch false t75080 [(2,t75081),(3,t75082),(6,t75083),(7,t75084),(8,t75085)])
theorem t40387_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,0,0,0,5,2] [] [] t40387 = true := by
  dsimp only [t40387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75080_ok,t75081_ok,t75082_ok,t75083_ok,t75084_ok,t75085_ok]
  decide +kernel
def t40386 : CertTree := (.branch false t75074 [(2,t75075),(5,t75076),(6,t75077),(7,t75078),(8,t75079)])
theorem t40386_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,0,0,0,5,2] [] [] t40386 = true := by
  dsimp only [t40386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75074_ok,t75075_ok,t75076_ok,t75077_ok,t75078_ok,t75079_ok]
  decide +kernel
def t40385 : CertTree := (.dual 10000 [(3333,p 0x5d13c63182108),(6667,p 0x113c63182108)] [])
theorem t40385_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,0,0,0,5,2] [] [] t40385 = true := by
  decide +kernel
def t40384 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t40384_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,0,0,5,2] [8] [] t40384 = true := by
  decide +kernel
def t40383 : CertTree := (.branch false t75068 [(2,t75069),(4,t75070),(5,t75071),(6,t75072),(7,t75073)])
theorem t40383_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,0,8,5,2] [] [] t40383 = true := by
  dsimp only [t40383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75068_ok,t75069_ok,t75070_ok,t75071_ok,t75072_ok,t75073_ok]
  decide +kernel
end Pure12L85
