import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207191 : CertTree := (.conflictDup 1 4 8 11)
theorem t207191_ok : checkTreeNode 12 85 15 [3,1,12,8,10,9,6,11,14,2,5] [] [] t207191 = true := by
  decide +kernel
def t207190 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t207190_ok : checkTreeNode 12 85 15 [3,1,12,8,10,9,6,11,0,2,5] [14] [] t207190 = true := by
  decide +kernel
def t207189 : CertTree := (.conflictDup 0 3 8 11)
theorem t207189_ok : checkTreeNode 12 85 15 [3,1,14,9,6,10,12,8,11,2,5] [] [] t207189 = true := by
  decide +kernel
def t207188 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207188_ok : checkTreeNode 12 85 15 [3,1,0,9,6,10,12,8,11,2,5] [14] [] t207188 = true := by
  decide +kernel
def t199292 : CertTree := (.conflictDup 3 5 6 8)
theorem t199292_ok : checkTreeNode 12 85 14 [3,1,0,8,11,9,6,13,10,2,5] [] [] t199292 = true := by
  decide +kernel
def t199291 : CertTree := (.conflictDup 0 3 8 11)
theorem t199291_ok : checkTreeNode 12 85 14 [3,1,13,8,11,9,6,0,10,2,5] [] [] t199291 = true := by
  decide +kernel
def t199290 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199290_ok : checkTreeNode 12 85 14 [3,1,0,8,11,9,6,0,10,2,5] [13] [] t199290 = true := by
  decide +kernel
def t199289 : CertTree := (.branch false t207190 [(8,t207191)])
theorem t199289_ok : checkTreeNode 12 85 14 [3,1,12,8,10,9,6,11,0,2,5] [] [] t199289 = true := by
  dsimp only [t199289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207190_ok,t207191_ok]
  decide +kernel
def t199280 : CertTree := (.conflictDup 0 3 8 10)
theorem t199280_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,9,8,13,2,5] [] [] t199280 = true := by
  decide +kernel
def t199279 : CertTree := (.conflictDup 3 5 5 7)
theorem t199279_ok : checkTreeNode 12 85 14 [3,1,11,13,6,10,9,8,0,2,5] [] [] t199279 = true := by
  decide +kernel
def t199278 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199278_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,9,8,0,2,5] [13] [] t199278 = true := by
  decide +kernel
def t199277 : CertTree := (.conflictDup 5 7 7 9)
theorem t199277_ok : checkTreeNode 12 85 14 [3,1,10,0,6,12,9,8,13,2,5] [] [] t199277 = true := by
  decide +kernel
def t199276 : CertTree := (.conflictDup 2 5 5 8)
theorem t199276_ok : checkTreeNode 12 85 14 [3,1,10,13,6,12,9,8,0,2,5] [] [] t199276 = true := by
  decide +kernel
def t199275 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199275_ok : checkTreeNode 12 85 14 [3,1,10,0,6,12,9,8,0,2,5] [13] [] t199275 = true := by
  decide +kernel
def t199274 : CertTree := (.branch false t207188 [(2,t207189)])
theorem t199274_ok : checkTreeNode 12 85 14 [3,1,0,9,6,10,12,8,11,2,5] [] [] t199274 = true := by
  dsimp only [t199274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207188_ok,t207189_ok]
  decide +kernel
def t199273 : CertTree := (.conflictDup 0 3 8 10)
theorem t199273_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,8,9,13,2,5] [] [] t199273 = true := by
  decide +kernel
def t199272 : CertTree := (.conflictDup 2 4 4 7)
theorem t199272_ok : checkTreeNode 12 85 14 [3,1,11,13,6,10,8,9,0,2,5] [] [] t199272 = true := by
  decide +kernel
def t199271 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199271_ok : checkTreeNode 12 85 14 [3,1,11,0,6,10,8,9,0,2,5] [13] [] t199271 = true := by
  decide +kernel
def t199270 : CertTree := (.conflictDup 5 7 8 11)
theorem t199270_ok : checkTreeNode 12 85 14 [3,1,10,0,6,12,8,9,13,2,5] [] [] t199270 = true := by
  decide +kernel
def t199269 : CertTree := (.conflictDup 2 5 5 8)
theorem t199269_ok : checkTreeNode 12 85 14 [3,1,10,13,6,12,8,9,0,2,5] [] [] t199269 = true := by
  decide +kernel
def t199268 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199268_ok : checkTreeNode 12 85 14 [3,1,10,0,6,12,8,9,0,2,5] [13] [] t199268 = true := by
  decide +kernel
def t199267 : CertTree := (.conflictDup 3 6 7 11)
theorem t199267_ok : checkTreeNode 12 85 14 [3,1,0,9,6,13,8,11,10,2,5] [] [] t199267 = true := by
  decide +kernel
def t199266 : CertTree := (.conflictDup 0 3 8 11)
theorem t199266_ok : checkTreeNode 12 85 14 [3,1,13,9,6,0,8,11,10,2,5] [] [] t199266 = true := by
  decide +kernel
def t199265 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199265_ok : checkTreeNode 12 85 14 [3,1,0,9,6,0,8,11,10,2,5] [13] [] t199265 = true := by
  decide +kernel
def t181627 : CertTree := (.conflictDup 3 5 6 8)
theorem t181627_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,6,12,9,2,5] [] [] t181627 = true := by
  decide +kernel
def t181626 : CertTree := (.conflictDup 3 5 5 7)
theorem t181626_ok : checkTreeNode 12 85 13 [3,1,0,8,10,12,6,0,9,2,5] [] [] t181626 = true := by
  decide +kernel
def t181625 : CertTree := (.conflictDup 0 3 8 11)
theorem t181625_ok : checkTreeNode 12 85 13 [3,1,12,8,10,0,6,0,9,2,5] [] [] t181625 = true := by
  decide +kernel
def t181624 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181624_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,6,0,9,2,5] [12] [] t181624 = true := by
  decide +kernel
def t181623 : CertTree := (.conflictDup 3 5 8 11)
theorem t181623_ok : checkTreeNode 12 85 13 [3,1,0,8,11,10,6,9,12,2,5] [] [] t181623 = true := by
  decide +kernel
def t181622 : CertTree := (.conflictDup 0 3 5 7)
theorem t181622_ok : checkTreeNode 12 85 13 [3,1,12,8,11,10,6,9,0,2,5] [] [] t181622 = true := by
  decide +kernel
def t181621 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181621_ok : checkTreeNode 12 85 13 [3,1,0,8,11,10,6,9,0,2,5] [12] [] t181621 = true := by
  decide +kernel
def t181620 : CertTree := (.conflictDup 4 6 7 9)
theorem t181620_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,6,9,12,2,5] [] [] t181620 = true := by
  decide +kernel
def t181619 : CertTree := (.conflictDup 1 4 4 6)
theorem t181619_ok : checkTreeNode 12 85 13 [3,1,12,8,10,11,6,9,0,2,5] [] [] t181619 = true := by
  decide +kernel
def t181618 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181618_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,6,9,0,2,5] [12] [] t181618 = true := by
  decide +kernel
def t181617 : CertTree := (.branch false t199290 [(2,t199291),(7,t199292)])
theorem t181617_ok : checkTreeNode 12 85 13 [3,1,0,8,11,9,6,0,10,2,5] [] [] t181617 = true := by
  dsimp only [t181617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199290_ok,t199291_ok,t199292_ok]
  decide +kernel
def t181616 : CertTree := (.conflictDup 3 5 8 11)
theorem t181616_ok : checkTreeNode 12 85 13 [3,1,0,8,11,9,6,10,12,2,5] [] [] t181616 = true := by
  decide +kernel
def t181615 : CertTree := (.conflictDup 0 3 6 8)
theorem t181615_ok : checkTreeNode 12 85 13 [3,1,12,8,11,9,6,10,0,2,5] [] [] t181615 = true := by
  decide +kernel
def t181614 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181614_ok : checkTreeNode 12 85 13 [3,1,0,8,11,9,6,10,0,2,5] [12] [] t181614 = true := by
  decide +kernel
def t181613 : CertTree := (.conflictDup 4 6 8 11)
theorem t181613_ok : checkTreeNode 12 85 13 [3,1,0,8,10,9,6,11,12,2,5] [] [] t181613 = true := by
  decide +kernel
def t181612 : CertTree := (.advance 1 3 t199289)
theorem t181612_ok : checkTreeNode 12 85 13 [3,1,12,8,10,9,6,11,0,2,5] [] [] t181612 = true := by
  dsimp only [t181612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199289_ok]
  decide +kernel
def t181611 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181611_ok : checkTreeNode 12 85 13 [3,1,0,8,10,9,6,11,0,2,5] [12] [] t181611 = true := by
  decide +kernel
def t181610 : CertTree := (.conflictDup 5 7 8 11)
theorem t181610_ok : checkTreeNode 12 85 13 [3,1,0,8,9,12,6,10,11,2,5] [] [] t181610 = true := by
  decide +kernel
def t181609 : CertTree := (.conflictDup 1 3 8 10)
theorem t181609_ok : checkTreeNode 12 85 13 [3,1,12,8,9,0,6,10,11,2,5] [] [] t181609 = true := by
  decide +kernel
def t181608 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181608_ok : checkTreeNode 12 85 13 [3,1,0,8,9,0,6,10,11,2,5] [12] [] t181608 = true := by
  decide +kernel
def t181607 : CertTree := (.conflictDup 6 8 8 11)
theorem t181607_ok : checkTreeNode 12 85 13 [3,1,0,8,9,10,6,12,11,2,5] [] [] t181607 = true := by
  decide +kernel
def t181606 : CertTree := (.conflictDup 1 3 8 10)
theorem t181606_ok : checkTreeNode 12 85 13 [3,1,12,8,9,10,6,0,11,2,5] [] [] t181606 = true := by
  decide +kernel
def t181605 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181605_ok : checkTreeNode 12 85 13 [3,1,0,8,9,10,6,0,11,2,5] [12] [] t181605 = true := by
  decide +kernel
def t181545 : CertTree := (.branch false t199278 [(3,t199279),(8,t199280)])
theorem t181545_ok : checkTreeNode 12 85 13 [3,1,11,0,6,10,9,8,0,2,5] [] [] t181545 = true := by
  dsimp only [t181545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199278_ok,t199279_ok,t199280_ok]
  decide +kernel
def t181544 : CertTree := (.conflictDup 4 6 8 11)
theorem t181544_ok : checkTreeNode 12 85 13 [3,1,0,10,6,12,9,8,11,2,5] [] [] t181544 = true := by
  decide +kernel
def t181543 : CertTree := (.conflictDup 1 3 8 10)
theorem t181543_ok : checkTreeNode 12 85 13 [3,1,12,10,6,0,9,8,11,2,5] [] [] t181543 = true := by
  decide +kernel
def t181542 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181542_ok : checkTreeNode 12 85 13 [3,1,0,10,6,0,9,8,11,2,5] [12] [] t181542 = true := by
  decide +kernel
def t181541 : CertTree := (.conflictDup 0 3 8 10)
theorem t181541_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,9,8,12,2,5] [] [] t181541 = true := by
  decide +kernel
def t181540 : CertTree := (.branch false t199275 [(3,t199276),(8,t199277)])
theorem t181540_ok : checkTreeNode 12 85 13 [3,1,10,0,6,12,9,8,0,2,5] [] [] t181540 = true := by
  dsimp only [t181540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199275_ok,t199276_ok,t199277_ok]
  decide +kernel
def t181539 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t181539_ok : checkTreeNode 12 85 13 [3,1,10,12,6,0,9,8,0,2,5] [] [] t181539 = true := by
  decide +kernel
def t181538 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t181538_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,9,8,0,2,5] [12] [] t181538 = true := by
  decide +kernel
def t181537 : CertTree := (.conflictDup 5 7 8 11)
theorem t181537_ok : checkTreeNode 12 85 13 [3,1,0,11,6,9,10,8,12,2,5] [] [] t181537 = true := by
  decide +kernel
def t181536 : CertTree := (.conflictDup 0 4 5 8)
theorem t181536_ok : checkTreeNode 12 85 13 [3,1,12,11,6,9,10,8,0,2,5] [] [] t181536 = true := by
  decide +kernel
def t181535 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181535_ok : checkTreeNode 12 85 13 [3,1,0,11,6,9,10,8,0,2,5] [12] [] t181535 = true := by
  decide +kernel
def t181534 : CertTree := (.conflictDup 5 7 7 10)
theorem t181534_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,12,8,11,2,5] [] [] t181534 = true := by
  decide +kernel
def t181533 : CertTree := (.conflictDup 1 3 8 10)
theorem t181533_ok : checkTreeNode 12 85 13 [3,1,12,10,6,9,0,8,11,2,5] [] [] t181533 = true := by
  decide +kernel
def t181532 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181532_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,0,8,11,2,5] [12] [] t181532 = true := by
  decide +kernel
def t181531 : CertTree := (.conflictDup 6 8 8 11)
theorem t181531_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,11,8,12,2,5] [] [] t181531 = true := by
  decide +kernel
def t181530 : CertTree := (.conflictDup 2 5 5 8)
theorem t181530_ok : checkTreeNode 12 85 13 [3,1,12,10,6,9,11,8,0,2,5] [] [] t181530 = true := by
  decide +kernel
def t181529 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181529_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,11,8,0,2,5] [12] [] t181529 = true := by
  decide +kernel
def t181528 : CertTree := (.conflictDup 4 7 7 11)
theorem t181528_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,10,8,12,2,5] [] [] t181528 = true := by
  decide +kernel
def t181527 : CertTree := (.conflictDup 2 4 5 7)
theorem t181527_ok : checkTreeNode 12 85 13 [3,1,12,9,6,11,10,8,0,2,5] [] [] t181527 = true := by
  decide +kernel
def t181526 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181526_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,10,8,0,2,5] [12] [] t181526 = true := by
  decide +kernel
def t181525 : CertTree := (.advance 8 10 t199274)
theorem t181525_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,12,8,11,2,5] [] [] t181525 = true := by
  dsimp only [t181525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199274_ok]
  decide +kernel
def t181524 : CertTree := (.conflictDup 1 3 8 10)
theorem t181524_ok : checkTreeNode 12 85 13 [3,1,12,9,6,10,0,8,11,2,5] [] [] t181524 = true := by
  decide +kernel
def t181523 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181523_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,0,8,11,2,5] [12] [] t181523 = true := by
  decide +kernel
def t181522 : CertTree := (.conflictDup 6 8 8 11)
theorem t181522_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,11,8,12,2,5] [] [] t181522 = true := by
  decide +kernel
def t181521 : CertTree := (.conflictDup 2 4 5 7)
theorem t181521_ok : checkTreeNode 12 85 13 [3,1,12,9,6,10,11,8,0,2,5] [] [] t181521 = true := by
  decide +kernel
def t181520 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181520_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,11,8,0,2,5] [12] [] t181520 = true := by
  decide +kernel
def t181519 : CertTree := (.branch false t199271 [(3,t199272),(8,t199273)])
theorem t181519_ok : checkTreeNode 12 85 13 [3,1,11,0,6,10,8,9,0,2,5] [] [] t181519 = true := by
  dsimp only [t181519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199271_ok,t199272_ok,t199273_ok]
  decide +kernel
def t181518 : CertTree := (.conflictDup 4 6 8 11)
theorem t181518_ok : checkTreeNode 12 85 13 [3,1,0,10,6,12,8,9,11,2,5] [] [] t181518 = true := by
  decide +kernel
def t181517 : CertTree := (.conflictDup 1 3 8 10)
theorem t181517_ok : checkTreeNode 12 85 13 [3,1,12,10,6,0,8,9,11,2,5] [] [] t181517 = true := by
  decide +kernel
def t181516 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181516_ok : checkTreeNode 12 85 13 [3,1,0,10,6,0,8,9,11,2,5] [12] [] t181516 = true := by
  decide +kernel
def t181515 : CertTree := (.conflictDup 0 3 8 10)
theorem t181515_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,8,9,12,2,5] [] [] t181515 = true := by
  decide +kernel
def t181514 : CertTree := (.branch false t199268 [(3,t199269),(8,t199270)])
theorem t181514_ok : checkTreeNode 12 85 13 [3,1,10,0,6,12,8,9,0,2,5] [] [] t181514 = true := by
  dsimp only [t181514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199268_ok,t199269_ok,t199270_ok]
  decide +kernel
def t181513 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t181513_ok : checkTreeNode 12 85 13 [3,1,10,12,6,0,8,9,0,2,5] [] [] t181513 = true := by
  decide +kernel
def t181512 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t181512_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,8,9,0,2,5] [12] [] t181512 = true := by
  decide +kernel
def t181511 : CertTree := (.conflictDup 3 6 7 10)
theorem t181511_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,8,12,11,2,5] [] [] t181511 = true := by
  decide +kernel
def t181510 : CertTree := (.conflictDup 1 3 8 10)
theorem t181510_ok : checkTreeNode 12 85 13 [3,1,12,10,6,9,8,0,11,2,5] [] [] t181510 = true := by
  decide +kernel
def t181509 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181509_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,8,0,11,2,5] [12] [] t181509 = true := by
  decide +kernel
def t181508 : CertTree := (.conflictDup 6 8 8 11)
theorem t181508_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,8,11,12,2,5] [] [] t181508 = true := by
  decide +kernel
def t181507 : CertTree := (.conflictDup 2 5 5 8)
theorem t181507_ok : checkTreeNode 12 85 13 [3,1,12,10,6,9,8,11,0,2,5] [] [] t181507 = true := by
  decide +kernel
def t181506 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181506_ok : checkTreeNode 12 85 13 [3,1,0,10,6,9,8,11,0,2,5] [12] [] t181506 = true := by
  decide +kernel
def t181505 : CertTree := (.branch false t199265 [(2,t199266),(5,t199267)])
theorem t181505_ok : checkTreeNode 12 85 13 [3,1,0,9,6,0,8,11,10,2,5] [] [] t181505 = true := by
  dsimp only [t181505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199265_ok,t199266_ok,t199267_ok]
  decide +kernel
def t181504 : CertTree := (.conflictDup 5 7 8 11)
theorem t181504_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,8,10,12,2,5] [] [] t181504 = true := by
  decide +kernel
def t181503 : CertTree := (.conflictDup 0 4 4 7)
theorem t181503_ok : checkTreeNode 12 85 13 [3,1,12,9,6,11,8,10,0,2,5] [] [] t181503 = true := by
  decide +kernel
def t181502 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181502_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,8,10,0,2,5] [12] [] t181502 = true := by
  decide +kernel
def t181501 : CertTree := (.conflictDup 6 8 8 11)
theorem t181501_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,8,11,12,2,5] [] [] t181501 = true := by
  decide +kernel
def t181500 : CertTree := (.conflictDup 0 3 4 6)
theorem t181500_ok : checkTreeNode 12 85 13 [3,1,12,9,6,10,8,11,0,2,5] [] [] t181500 = true := by
  decide +kernel
def t181499 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181499_ok : checkTreeNode 12 85 13 [3,1,0,9,6,10,8,11,0,2,5] [12] [] t181499 = true := by
  decide +kernel
def t150953 : CertTree := (.branch false t181624 [(2,t181625),(5,t181626),(7,t181627)])
theorem t150953_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,0,9,2,5] [] [] t150953 = true := by
  dsimp only [t150953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181624_ok,t181625_ok,t181626_ok,t181627_ok]
  decide +kernel
def t150952 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t150952_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,6,9,11,2,5] [] [] t150952 = true := by
  decide +kernel
def t150951 : CertTree := (.branch false t181621 [(2,t181622),(8,t181623)])
theorem t150951_ok : checkTreeNode 12 85 12 [3,1,0,8,11,10,6,9,0,2,5] [] [] t150951 = true := by
  dsimp only [t150951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181621_ok,t181622_ok,t181623_ok]
  decide +kernel
def t150950 : CertTree := (.conflictDup 0 3 6 8)
theorem t150950_ok : checkTreeNode 12 85 12 [3,1,11,8,0,10,6,9,0,2,5] [] [] t150950 = true := by
  decide +kernel
def t150949 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150949_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,6,9,0,2,5] [11] [] t150949 = true := by
  decide +kernel
def t150948 : CertTree := (.conflictDup 3 5 8 11)
theorem t150948_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,9,11,2,5] [] [] t150948 = true := by
  decide +kernel
def t150947 : CertTree := (.branch false t181618 [(2,t181619),(8,t181620)])
theorem t150947_ok : checkTreeNode 12 85 12 [3,1,0,8,10,11,6,9,0,2,5] [] [] t150947 = true := by
  dsimp only [t150947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181618_ok,t181619_ok,t181620_ok]
  decide +kernel
def t150946 : CertTree := (.conflictDup 0 3 6 8)
theorem t150946_ok : checkTreeNode 12 85 12 [3,1,11,8,10,0,6,9,0,2,5] [] [] t150946 = true := by
  decide +kernel
def t150945 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150945_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,9,0,2,5] [11] [] t150945 = true := by
  decide +kernel
def t150944 : CertTree := (.conflictDup 6 8 8 11)
theorem t150944_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,6,11,10,2,5] [] [] t150944 = true := by
  decide +kernel
def t150943 : CertTree := (.advance 8 10 t181617)
theorem t150943_ok : checkTreeNode 12 85 12 [3,1,0,8,11,9,6,0,10,2,5] [] [] t150943 = true := by
  dsimp only [t150943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181617_ok]
  decide +kernel
def t150942 : CertTree := (.conflictDup 1 3 8 10)
theorem t150942_ok : checkTreeNode 12 85 12 [3,1,11,8,0,9,6,0,10,2,5] [] [] t150942 = true := by
  decide +kernel
def t150941 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150941_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,6,0,10,2,5] [11] [] t150941 = true := by
  decide +kernel
def t150940 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t150940_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,6,10,11,2,5] [] [] t150940 = true := by
  decide +kernel
def t150939 : CertTree := (.branch false t181614 [(2,t181615),(8,t181616)])
theorem t150939_ok : checkTreeNode 12 85 12 [3,1,0,8,11,9,6,10,0,2,5] [] [] t150939 = true := by
  dsimp only [t150939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181614_ok,t181615_ok,t181616_ok]
  decide +kernel
def t150938 : CertTree := (.conflictDup 0 3 5 7)
theorem t150938_ok : checkTreeNode 12 85 12 [3,1,11,8,0,9,6,10,0,2,5] [] [] t150938 = true := by
  decide +kernel
def t150937 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150937_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,6,10,0,2,5] [11] [] t150937 = true := by
  decide +kernel
def t150936 : CertTree := (.conflictDup 3 5 8 11)
theorem t150936_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,6,0,11,2,5] [] [] t150936 = true := by
  decide +kernel
def t150935 : CertTree := (.branch false t181611 [(2,t181612),(8,t181613)])
theorem t150935_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,6,11,0,2,5] [] [] t150935 = true := by
  dsimp only [t150935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181611_ok,t181612_ok,t181613_ok]
  decide +kernel
def t150934 : CertTree := (.conflictDup 0 3 5 7)
theorem t150934_ok : checkTreeNode 12 85 12 [3,1,11,8,10,9,6,0,0,2,5] [] [] t150934 = true := by
  decide +kernel
def t150933 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150933_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,6,0,0,2,5] [11] [] t150933 = true := by
  decide +kernel
def t150932 : CertTree := (.branch false t181608 [(2,t181609),(5,t181610)])
theorem t150932_ok : checkTreeNode 12 85 12 [3,1,0,8,9,0,6,10,11,2,5] [] [] t150932 = true := by
  dsimp only [t150932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181608_ok,t181609_ok,t181610_ok]
  decide +kernel
def t150931 : CertTree := (.conflictDup 3 5 5 7)
theorem t150931_ok : checkTreeNode 12 85 12 [3,1,0,8,9,11,6,10,0,2,5] [] [] t150931 = true := by
  decide +kernel
def t150930 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e4473143988),(1,p 0x318c)] [])
theorem t150930_ok : checkTreeNode 12 85 12 [3,1,11,8,9,0,6,10,0,2,5] [] [] t150930 = true := by
  decide +kernel
def t150929 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150929_ok : checkTreeNode 12 85 12 [3,1,0,8,9,0,6,10,0,2,5] [11] [] t150929 = true := by
  decide +kernel
def t150928 : CertTree := (.branch false t181605 [(2,t181606),(7,t181607)])
theorem t150928_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,6,0,11,2,5] [] [] t150928 = true := by
  dsimp only [t150928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181605_ok,t181606_ok,t181607_ok]
  decide +kernel
def t150927 : CertTree := (.conflictDup 3 5 6 8)
theorem t150927_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,6,11,0,2,5] [] [] t150927 = true := by
  decide +kernel
def t150926 : CertTree := (.conflictDup 2 4 4 6)
theorem t150926_ok : checkTreeNode 12 85 12 [3,1,11,8,9,10,6,0,0,2,5] [] [] t150926 = true := by
  decide +kernel
def t150925 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150925_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,6,0,0,2,5] [11] [] t150925 = true := by
  decide +kernel
def t150820 : CertTree := (.conflictDup 5 7 7 9)
theorem t150820_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,9,8,11,2,5] [] [] t150820 = true := by
  decide +kernel
def t150819 : CertTree := (.conflictDup 3 5 6 8)
theorem t150819_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,9,8,0,2,5] [] [] t150819 = true := by
  decide +kernel
def t150818 : CertTree := (.advance 1 3 t181545)
theorem t150818_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,9,8,0,2,5] [] [] t150818 = true := by
  dsimp only [t150818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181545_ok]
  decide +kernel
def t150817 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150817_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,9,8,0,2,5] [11] [] t150817 = true := by
  decide +kernel
def t150816 : CertTree := (.branch false t181542 [(2,t181543),(5,t181544)])
theorem t150816_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,9,8,11,2,5] [] [] t150816 = true := by
  dsimp only [t150816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181542_ok,t181543_ok,t181544_ok]
  decide +kernel
def t150815 : CertTree := (.conflictDup 4 6 6 8)
theorem t150815_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,9,8,0,2,5] [] [] t150815 = true := by
  decide +kernel
def t150814 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t150814_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,9,8,0,2,5] [] [] t150814 = true := by
  decide +kernel
def t150813 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150813_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,9,8,0,2,5] [11] [] t150813 = true := by
  decide +kernel
def t150812 : CertTree := (.branch false t181538 [(3,t181539),(5,t181540),(8,t181541)])
theorem t150812_ok : checkTreeNode 12 85 12 [3,1,10,0,6,0,9,8,0,2,5] [] [] t150812 = true := by
  dsimp only [t150812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181538_ok,t181539_ok,t181540_ok,t181541_ok]
  decide +kernel
def t150811 : CertTree := (.conflictDup 6 8 8 11)
theorem t150811_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,10,8,11,2,5] [] [] t150811 = true := by
  decide +kernel
def t150810 : CertTree := (.branch false t181535 [(2,t181536),(8,t181537)])
theorem t150810_ok : checkTreeNode 12 85 12 [3,1,0,11,6,9,10,8,0,2,5] [] [] t150810 = true := by
  dsimp only [t150810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181535_ok,t181536_ok,t181537_ok]
  decide +kernel
def t150809 : CertTree := (.conflictDup 0 3 4 6)
theorem t150809_ok : checkTreeNode 12 85 12 [3,1,11,0,6,9,10,8,0,2,5] [] [] t150809 = true := by
  decide +kernel
def t150808 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150808_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,10,8,0,2,5] [11] [] t150808 = true := by
  decide +kernel
def t150807 : CertTree := (.branch false t181532 [(2,t181533),(6,t181534)])
theorem t150807_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,0,8,11,2,5] [] [] t150807 = true := by
  dsimp only [t150807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181532_ok,t181533_ok,t181534_ok]
  decide +kernel
def t150806 : CertTree := (.branch false t181529 [(2,t181530),(8,t181531)])
theorem t150806_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,11,8,0,2,5] [] [] t150806 = true := by
  dsimp only [t150806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181529_ok,t181530_ok,t181531_ok]
  decide +kernel
def t150805 : CertTree := (.conflictDup 0 3 4 6)
theorem t150805_ok : checkTreeNode 12 85 12 [3,1,11,10,6,9,0,8,0,2,5] [] [] t150805 = true := by
  decide +kernel
def t150804 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150804_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,0,8,0,2,5] [11] [] t150804 = true := by
  decide +kernel
def t150803 : CertTree := (.conflictDup 6 8 8 11)
theorem t150803_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,10,8,11,2,5] [] [] t150803 = true := by
  decide +kernel
def t150802 : CertTree := (.branch false t181526 [(2,t181527),(8,t181528)])
theorem t150802_ok : checkTreeNode 12 85 12 [3,1,0,9,6,11,10,8,0,2,5] [] [] t150802 = true := by
  dsimp only [t150802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181526_ok,t181527_ok,t181528_ok]
  decide +kernel
def t150801 : CertTree := (.conflictDup 0 3 3 5)
theorem t150801_ok : checkTreeNode 12 85 12 [3,1,11,9,6,0,10,8,0,2,5] [] [] t150801 = true := by
  decide +kernel
def t150800 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150800_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,10,8,0,2,5] [11] [] t150800 = true := by
  decide +kernel
def t150799 : CertTree := (.branch false t181523 [(2,t181524),(6,t181525)])
theorem t150799_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,0,8,11,2,5] [] [] t150799 = true := by
  dsimp only [t150799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181523_ok,t181524_ok,t181525_ok]
  decide +kernel
def t150798 : CertTree := (.branch false t181520 [(2,t181521),(8,t181522)])
theorem t150798_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,11,8,0,2,5] [] [] t150798 = true := by
  dsimp only [t150798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181520_ok,t181521_ok,t181522_ok]
  decide +kernel
def t150797 : CertTree := (.conflictDup 0 3 3 5)
theorem t150797_ok : checkTreeNode 12 85 12 [3,1,11,9,6,10,0,8,0,2,5] [] [] t150797 = true := by
  decide +kernel
def t150796 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150796_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,0,8,0,2,5] [11] [] t150796 = true := by
  decide +kernel
def t150795 : CertTree := (.conflictDup 5 7 8 11)
theorem t150795_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,8,9,11,2,5] [] [] t150795 = true := by
  decide +kernel
def t150794 : CertTree := (.conflictDup 3 5 6 8)
theorem t150794_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,8,9,0,2,5] [] [] t150794 = true := by
  decide +kernel
def t150793 : CertTree := (.advance 1 3 t181519)
theorem t150793_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,8,9,0,2,5] [] [] t150793 = true := by
  dsimp only [t150793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181519_ok]
  decide +kernel
def t150792 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150792_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,8,9,0,2,5] [11] [] t150792 = true := by
  decide +kernel
def t150791 : CertTree := (.branch false t181516 [(2,t181517),(5,t181518)])
theorem t150791_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,8,9,11,2,5] [] [] t150791 = true := by
  dsimp only [t150791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181516_ok,t181517_ok,t181518_ok]
  decide +kernel
def t150790 : CertTree := (.conflictDup 4 6 6 8)
theorem t150790_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,8,9,0,2,5] [] [] t150790 = true := by
  decide +kernel
def t150789 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t150789_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,8,9,0,2,5] [] [] t150789 = true := by
  decide +kernel
def t150788 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150788_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,8,9,0,2,5] [11] [] t150788 = true := by
  decide +kernel
def t150787 : CertTree := (.branch false t181512 [(3,t181513),(5,t181514),(8,t181515)])
theorem t150787_ok : checkTreeNode 12 85 12 [3,1,10,0,6,0,8,9,0,2,5] [] [] t150787 = true := by
  dsimp only [t150787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181512_ok,t181513_ok,t181514_ok,t181515_ok]
  decide +kernel
def t150786 : CertTree := (.conflictDup 6 8 8 11)
theorem t150786_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,8,10,11,2,5] [] [] t150786 = true := by
  decide +kernel
def t150785 : CertTree := (.conflictDup 3 5 5 7)
theorem t150785_ok : checkTreeNode 12 85 12 [3,1,0,11,6,9,8,10,0,2,5] [] [] t150785 = true := by
  decide +kernel
def t150784 : CertTree := (.conflictDup 0 3 4 6)
theorem t150784_ok : checkTreeNode 12 85 12 [3,1,11,0,6,9,8,10,0,2,5] [] [] t150784 = true := by
  decide +kernel
def t150783 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150783_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,8,10,0,2,5] [11] [] t150783 = true := by
  decide +kernel
def t150782 : CertTree := (.branch false t181509 [(2,t181510),(7,t181511)])
theorem t150782_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,8,0,11,2,5] [] [] t150782 = true := by
  dsimp only [t150782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181509_ok,t181510_ok,t181511_ok]
  decide +kernel
def t150781 : CertTree := (.branch false t181506 [(2,t181507),(8,t181508)])
theorem t150781_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,8,11,0,2,5] [] [] t150781 = true := by
  dsimp only [t150781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181506_ok,t181507_ok,t181508_ok]
  decide +kernel
def t150780 : CertTree := (.conflictDup 0 3 4 6)
theorem t150780_ok : checkTreeNode 12 85 12 [3,1,11,10,6,9,8,0,0,2,5] [] [] t150780 = true := by
  decide +kernel
def t150779 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150779_ok : checkTreeNode 12 85 12 [3,1,0,10,6,9,8,0,0,2,5] [11] [] t150779 = true := by
  decide +kernel
def t150778 : CertTree := (.advance 8 10 t181505)
theorem t150778_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,8,11,10,2,5] [] [] t150778 = true := by
  dsimp only [t150778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181505_ok]
  decide +kernel
def t150777 : CertTree := (.conflictDup 4 6 8 11)
theorem t150777_ok : checkTreeNode 12 85 12 [3,1,0,9,6,11,8,0,10,2,5] [] [] t150777 = true := by
  decide +kernel
def t150776 : CertTree := (.conflictDup 1 3 8 10)
theorem t150776_ok : checkTreeNode 12 85 12 [3,1,11,9,6,0,8,0,10,2,5] [] [] t150776 = true := by
  decide +kernel
def t150775 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150775_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,8,0,10,2,5] [11] [] t150775 = true := by
  decide +kernel
def t150774 : CertTree := (.conflictDup 6 8 8 11)
theorem t150774_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,8,10,11,2,5] [] [] t150774 = true := by
  decide +kernel
def t150773 : CertTree := (.branch false t181502 [(2,t181503),(8,t181504)])
theorem t150773_ok : checkTreeNode 12 85 12 [3,1,0,9,6,11,8,10,0,2,5] [] [] t150773 = true := by
  dsimp only [t150773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181502_ok,t181503_ok,t181504_ok]
  decide +kernel
def t150772 : CertTree := (.conflictDup 0 3 3 5)
theorem t150772_ok : checkTreeNode 12 85 12 [3,1,11,9,6,0,8,10,0,2,5] [] [] t150772 = true := by
  decide +kernel
def t150771 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150771_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,8,10,0,2,5] [11] [] t150771 = true := by
  decide +kernel
def t150770 : CertTree := (.conflictDup 5 7 8 11)
theorem t150770_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,8,0,11,2,5] [] [] t150770 = true := by
  decide +kernel
def t150769 : CertTree := (.branch false t181499 [(2,t181500),(8,t181501)])
theorem t150769_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,8,11,0,2,5] [] [] t150769 = true := by
  dsimp only [t150769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181499_ok,t181500_ok,t181501_ok]
  decide +kernel
def t150768 : CertTree := (.conflictDup 0 4 4 7)
theorem t150768_ok : checkTreeNode 12 85 12 [3,1,11,9,6,10,8,0,0,2,5] [] [] t150768 = true := by
  decide +kernel
def t150767 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150767_ok : checkTreeNode 12 85 12 [3,1,0,9,6,10,8,0,0,2,5] [11] [] t150767 = true := by
  decide +kernel
def t111323 : CertTree := (.conflictDup 6 8 8 11)
theorem t111323_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,10,9,2,5] [] [] t111323 = true := by
  decide +kernel
def t111322 : CertTree := (.conflictDup 5 7 8 11)
theorem t111322_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,6,0,9,2,5] [] [] t111322 = true := by
  decide +kernel
def t111321 : CertTree := (.advance 8 10 t150953)
theorem t111321_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,6,0,9,2,5] [] [] t111321 = true := by
  dsimp only [t111321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150953_ok]
  decide +kernel
def t111320 : CertTree := (.conflictDup 1 3 8 10)
theorem t111320_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,6,0,9,2,5] [] [] t111320 = true := by
  decide +kernel
def t111319 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t111319_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,0,9,2,5] [10] [] t111319 = true := by
  decide +kernel
def t111318 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t111318_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,9,10,2,5] [] [] t111318 = true := by
  decide +kernel
def t111317 : CertTree := (.branch false t150949 [(2,t150950),(4,t150951),(8,t150952)])
theorem t111317_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,6,9,0,2,5] [] [] t111317 = true := by
  dsimp only [t111317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150949_ok,t150950_ok,t150951_ok,t150952_ok]
  decide +kernel
def t111316 : CertTree := (.branch false t150945 [(2,t150946),(5,t150947),(8,t150948)])
theorem t111316_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,6,9,0,2,5] [] [] t111316 = true := by
  dsimp only [t111316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150945_ok,t150946_ok,t150947_ok,t150948_ok]
  decide +kernel
def t111315 : CertTree := (.dual 5 [(1,p 0x5ca4a07962948),(3,p 0x1a294a)] [])
theorem t111315_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,6,9,0,2,5] [] [] t111315 = true := by
  decide +kernel
def t111314 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111314_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,9,0,2,5] [10] [] t111314 = true := by
  decide +kernel
def t111313 : CertTree := (.branch false t150941 [(2,t150942),(4,t150943),(7,t150944)])
theorem t111313_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,6,0,10,2,5] [] [] t111313 = true := by
  dsimp only [t111313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150941_ok,t150942_ok,t150943_ok,t150944_ok]
  decide +kernel
def t111312 : CertTree := (.branch false t150937 [(2,t150938),(4,t150939),(8,t150940)])
theorem t111312_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,6,10,0,2,5] [] [] t111312 = true := by
  dsimp only [t111312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150937_ok,t150938_ok,t150939_ok,t150940_ok]
  decide +kernel
def t111311 : CertTree := (.branch false t150933 [(2,t150934),(7,t150935),(8,t150936)])
theorem t111311_ok : checkTreeNode 12 85 11 [3,1,0,8,10,9,6,0,0,2,5] [] [] t111311 = true := by
  dsimp only [t111311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150933_ok,t150934_ok,t150935_ok,t150936_ok]
  decide +kernel
def t111310 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t111310_ok : checkTreeNode 12 85 11 [3,1,10,8,0,9,6,0,0,2,5] [] [] t111310 = true := by
  decide +kernel
def t111309 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111309_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,6,0,0,2,5] [10] [] t111309 = true := by
  decide +kernel
def t111308 : CertTree := (.conflictDup 3 5 8 11)
theorem t111308_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,6,0,10,2,5] [] [] t111308 = true := by
  decide +kernel
def t111307 : CertTree := (.branch false t150929 [(2,t150930),(5,t150931),(8,t150932)])
theorem t111307_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,6,10,0,2,5] [] [] t111307 = true := by
  dsimp only [t111307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150929_ok,t150930_ok,t150931_ok,t150932_ok]
  decide +kernel
def t111306 : CertTree := (.branch false t150925 [(2,t150926),(7,t150927),(8,t150928)])
theorem t111306_ok : checkTreeNode 12 85 11 [3,1,0,8,9,10,6,0,0,2,5] [] [] t111306 = true := by
  dsimp only [t111306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150925_ok,t150926_ok,t150927_ok,t150928_ok]
  decide +kernel
def t111305 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t111305_ok : checkTreeNode 12 85 11 [3,1,10,8,9,0,6,0,0,2,5] [] [] t111305 = true := by
  decide +kernel
def t111304 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111304_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,6,0,0,2,5] [10] [] t111304 = true := by
  decide +kernel
def t111238 : CertTree := (.conflictDup 6 8 8 11)
theorem t111238_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,9,8,10,2,5] [] [] t111238 = true := by
  decide +kernel
def t111237 : CertTree := (.branch false t150817 [(2,t150818),(3,t150819),(8,t150820)])
theorem t111237_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,9,8,0,2,5] [] [] t111237 = true := by
  dsimp only [t111237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150817_ok,t150818_ok,t150819_ok,t150820_ok]
  decide +kernel
def t111236 : CertTree := (.branch false t150813 [(2,t150814),(5,t150815),(8,t150816)])
theorem t111236_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,9,8,0,2,5] [] [] t111236 = true := by
  dsimp only [t111236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150813_ok,t150814_ok,t150815_ok,t150816_ok]
  decide +kernel
def t111235 : CertTree := (.advance 1 3 t150812)
theorem t111235_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,9,8,0,2,5] [] [] t111235 = true := by
  dsimp only [t111235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150812_ok]
  decide +kernel
def t111234 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111234_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,9,8,0,2,5] [10] [] t111234 = true := by
  decide +kernel
def t111233 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t111233_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,0,8,10,2,5] [] [] t111233 = true := by
  decide +kernel
def t111232 : CertTree := (.branch false t150808 [(2,t150809),(3,t150810),(8,t150811)])
theorem t111232_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,10,8,0,2,5] [] [] t111232 = true := by
  dsimp only [t111232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150808_ok,t150809_ok,t150810_ok,t150811_ok]
  decide +kernel
def t111231 : CertTree := (.branch false t150804 [(2,t150805),(6,t150806),(8,t150807)])
theorem t111231_ok : checkTreeNode 12 85 11 [3,1,0,10,6,9,0,8,0,2,5] [] [] t111231 = true := by
  dsimp only [t111231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150804_ok,t150805_ok,t150806_ok,t150807_ok]
  decide +kernel
def t111230 : CertTree := (.dual 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] [])
theorem t111230_ok : checkTreeNode 12 85 11 [3,1,10,0,6,9,0,8,0,2,5] [] [] t111230 = true := by
  decide +kernel
def t111229 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111229_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,0,8,0,2,5] [10] [] t111229 = true := by
  decide +kernel
def t111228 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t111228_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,0,8,10,2,5] [] [] t111228 = true := by
  decide +kernel
def t111227 : CertTree := (.branch false t150800 [(2,t150801),(5,t150802),(8,t150803)])
theorem t111227_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,10,8,0,2,5] [] [] t111227 = true := by
  dsimp only [t111227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150800_ok,t150801_ok,t150802_ok,t150803_ok]
  decide +kernel
def t111226 : CertTree := (.branch false t150796 [(2,t150797),(6,t150798),(8,t150799)])
theorem t111226_ok : checkTreeNode 12 85 11 [3,1,0,9,6,10,0,8,0,2,5] [] [] t111226 = true := by
  dsimp only [t111226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150796_ok,t150797_ok,t150798_ok,t150799_ok]
  decide +kernel
def t111225 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t111225_ok : checkTreeNode 12 85 11 [3,1,10,9,6,0,0,8,0,2,5] [] [] t111225 = true := by
  decide +kernel
def t111224 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111224_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,0,8,0,2,5] [10] [] t111224 = true := by
  decide +kernel
def t111223 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t111223_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,10,9,2,5] [] [] t111223 = true := by
  decide +kernel
def t111222 : CertTree := (.conflictDup 4 6 8 11)
theorem t111222_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,8,0,9,2,5] [] [] t111222 = true := by
  decide +kernel
def t111221 : CertTree := (.conflictDup 3 5 8 11)
theorem t111221_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,8,0,9,2,5] [] [] t111221 = true := by
  decide +kernel
def t111220 : CertTree := (.conflictDup 1 3 8 10)
theorem t111220_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,8,0,9,2,5] [] [] t111220 = true := by
  decide +kernel
def t111219 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t111219_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,0,9,2,5] [10] [] t111219 = true := by
  decide +kernel
def t111218 : CertTree := (.conflictDup 6 8 8 11)
theorem t111218_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,9,10,2,5] [] [] t111218 = true := by
  decide +kernel
def t111217 : CertTree := (.branch false t150792 [(2,t150793),(3,t150794),(8,t150795)])
theorem t111217_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,8,9,0,2,5] [] [] t111217 = true := by
  dsimp only [t111217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150792_ok,t150793_ok,t150794_ok,t150795_ok]
  decide +kernel
def t111216 : CertTree := (.branch false t150788 [(2,t150789),(5,t150790),(8,t150791)])
theorem t111216_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,8,9,0,2,5] [] [] t111216 = true := by
  dsimp only [t111216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150788_ok,t150789_ok,t150790_ok,t150791_ok]
  decide +kernel
def t111215 : CertTree := (.advance 1 3 t150787)
theorem t111215_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,8,9,0,2,5] [] [] t111215 = true := by
  dsimp only [t111215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150787_ok]
  decide +kernel
def t111214 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111214_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,8,9,0,2,5] [10] [] t111214 = true := by
  decide +kernel
def t111213 : CertTree := (.conflictDup 5 7 8 11)
theorem t111213_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,8,0,10,2,5] [] [] t111213 = true := by
  decide +kernel
def t111212 : CertTree := (.branch false t150783 [(2,t150784),(3,t150785),(8,t150786)])
theorem t111212_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,8,10,0,2,5] [] [] t111212 = true := by
  dsimp only [t111212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150783_ok,t150784_ok,t150785_ok,t150786_ok]
  decide +kernel
def t111211 : CertTree := (.branch false t150779 [(2,t150780),(7,t150781),(8,t150782)])
theorem t111211_ok : checkTreeNode 12 85 11 [3,1,0,10,6,9,8,0,0,2,5] [] [] t111211 = true := by
  dsimp only [t111211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150779_ok,t150780_ok,t150781_ok,t150782_ok]
  decide +kernel
def t111210 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t111210_ok : checkTreeNode 12 85 11 [3,1,10,0,6,9,8,0,0,2,5] [] [] t111210 = true := by
  decide +kernel
def t111209 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111209_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,8,0,0,2,5] [10] [] t111209 = true := by
  decide +kernel
def t111208 : CertTree := (.branch false t150775 [(2,t150776),(5,t150777),(7,t150778)])
theorem t111208_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,8,0,10,2,5] [] [] t111208 = true := by
  dsimp only [t111208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150775_ok,t150776_ok,t150777_ok,t150778_ok]
  decide +kernel
def t111207 : CertTree := (.branch false t150771 [(2,t150772),(5,t150773),(8,t150774)])
theorem t111207_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,8,10,0,2,5] [] [] t111207 = true := by
  dsimp only [t111207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150771_ok,t150772_ok,t150773_ok,t150774_ok]
  decide +kernel
def t111206 : CertTree := (.branch false t150767 [(2,t150768),(7,t150769),(8,t150770)])
theorem t111206_ok : checkTreeNode 12 85 11 [3,1,0,9,6,10,8,0,0,2,5] [] [] t111206 = true := by
  dsimp only [t111206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150767_ok,t150768_ok,t150769_ok,t150770_ok]
  decide +kernel
def t111205 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t111205_ok : checkTreeNode 12 85 11 [3,1,10,9,6,0,8,0,0,2,5] [] [] t111205 = true := by
  decide +kernel
def t111204 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111204_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,8,0,0,2,5] [10] [] t111204 = true := by
  decide +kernel
def t73058 : CertTree := (.branch false t111319 [(2,t111320),(4,t111321),(5,t111322),(7,t111323)])
theorem t73058_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,6,0,9,2,5] [] [] t73058 = true := by
  dsimp only [t73058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111319_ok,t111320_ok,t111321_ok,t111322_ok,t111323_ok]
  decide +kernel
def t73057 : CertTree := (.branch false t111314 [(2,t111315),(4,t111316),(5,t111317),(8,t111318)])
theorem t73057_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,6,9,0,2,5] [] [] t73057 = true := by
  dsimp only [t73057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111314_ok,t111315_ok,t111316_ok,t111317_ok,t111318_ok]
  decide +kernel
def t73056 : CertTree := (.branch false t111309 [(2,t111310),(4,t111311),(7,t111312),(8,t111313)])
theorem t73056_ok : checkTreeNode 12 85 10 [3,1,0,8,0,9,6,0,0,2,5] [] [] t73056 = true := by
  dsimp only [t73056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111309_ok,t111310_ok,t111311_ok,t111312_ok,t111313_ok]
  decide +kernel
def t73055 : CertTree := (.branch false t111304 [(2,t111305),(5,t111306),(7,t111307),(8,t111308)])
theorem t73055_ok : checkTreeNode 12 85 10 [3,1,0,8,9,0,6,0,0,2,5] [] [] t73055 = true := by
  dsimp only [t73055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111304_ok,t111305_ok,t111306_ok,t111307_ok,t111308_ok]
  decide +kernel
def t73054 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t73054_ok : checkTreeNode 12 85 10 [3,1,9,8,0,0,6,0,0,2,5] [] [] t73054 = true := by
  decide +kernel
def t73053 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t73053_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,6,0,0,2,5] [9] [] t73053 = true := by
  decide +kernel
def t73028 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t73028_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,0,8,9,2,5] [] [] t73028 = true := by
  decide +kernel
def t73027 : CertTree := (.branch false t111234 [(2,t111235),(3,t111236),(5,t111237),(8,t111238)])
theorem t73027_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,9,8,0,2,5] [] [] t73027 = true := by
  dsimp only [t73027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111234_ok,t111235_ok,t111236_ok,t111237_ok,t111238_ok]
  decide +kernel
def t73026 : CertTree := (.branch false t111229 [(2,t111230),(3,t111231),(6,t111232),(8,t111233)])
theorem t73026_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,0,8,0,2,5] [] [] t73026 = true := by
  dsimp only [t73026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111229_ok,t111230_ok,t111231_ok,t111232_ok,t111233_ok]
  decide +kernel
def t73025 : CertTree := (.branch false t111224 [(2,t111225),(5,t111226),(6,t111227),(8,t111228)])
theorem t73025_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,0,8,0,2,5] [] [] t73025 = true := by
  dsimp only [t73025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111224_ok,t111225_ok,t111226_ok,t111227_ok,t111228_ok]
  decide +kernel
def t73024 : CertTree := (.dual 2 [(1,p 0x52523c63182108),(1,p 0x3c63182108)] [])
theorem t73024_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,0,8,0,2,5] [] [] t73024 = true := by
  decide +kernel
def t73023 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t73023_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,0,8,0,2,5] [9] [] t73023 = true := by
  decide +kernel
def t73022 : CertTree := (.branch false t111219 [(2,t111220),(3,t111221),(5,t111222),(7,t111223)])
theorem t73022_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,8,0,9,2,5] [] [] t73022 = true := by
  dsimp only [t73022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111219_ok,t111220_ok,t111221_ok,t111222_ok,t111223_ok]
  decide +kernel
def t73021 : CertTree := (.branch false t111214 [(2,t111215),(3,t111216),(5,t111217),(8,t111218)])
theorem t73021_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,8,9,0,2,5] [] [] t73021 = true := by
  dsimp only [t73021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111214_ok,t111215_ok,t111216_ok,t111217_ok,t111218_ok]
  decide +kernel
def t73020 : CertTree := (.branch false t111209 [(2,t111210),(3,t111211),(7,t111212),(8,t111213)])
theorem t73020_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,8,0,0,2,5] [] [] t73020 = true := by
  dsimp only [t73020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111209_ok,t111210_ok,t111211_ok,t111212_ok,t111213_ok]
  decide +kernel
def t73019 : CertTree := (.branch false t111204 [(2,t111205),(5,t111206),(7,t111207),(8,t111208)])
theorem t73019_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,8,0,0,2,5] [] [] t73019 = true := by
  dsimp only [t73019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111204_ok,t111205_ok,t111206_ok,t111207_ok,t111208_ok]
  decide +kernel
def t73018 : CertTree := (.dual 2 [(1,p 0xa9084063182108),(1,p 0x1084063182108)] [])
theorem t73018_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,8,0,0,2,5] [] [] t73018 = true := by
  decide +kernel
def t73017 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t73017_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,8,0,0,2,5] [9] [] t73017 = true := by
  decide +kernel
def t39462 : CertTree := (.branch false t73053 [(2,t73054),(4,t73055),(5,t73056),(7,t73057),(8,t73058)])
theorem t39462_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,6,0,0,2,5] [] [] t39462 = true := by
  dsimp only [t39462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73053_ok,t73054_ok,t73055_ok,t73056_ok,t73057_ok,t73058_ok]
  decide +kernel
def t39461 : CertTree := (.dual 5 [(1,p 0xba2420e3cb24420c2104),(1,p 0x1544841c7962108),(1,p 0x84206962108)] [])
theorem t39461_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,6,0,0,2,5] [] [] t39461 = true := by
  decide +kernel
def t39460 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t39460_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,0,0,2,5] [8] [] t39460 = true := by
  decide +kernel
def t39452 : CertTree := (.dual 10001 [(1429,p 0xaa268c628b1c318818c2),(2857,p 0x44f34631458e18c4),(1428,p 0x113c63182108)] [])
theorem t39452_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,0,8,2,5] [] [] t39452 = true := by
  decide +kernel
def t39451 : CertTree := (.branch false t73023 [(2,t73024),(3,t73025),(5,t73026),(6,t73027),(8,t73028)])
theorem t39451_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,0,8,0,2,5] [] [] t39451 = true := by
  dsimp only [t39451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73023_ok,t73024_ok,t73025_ok,t73026_ok,t73027_ok,t73028_ok]
  decide +kernel
def t39450 : CertTree := (.branch false t73017 [(2,t73018),(3,t73019),(5,t73020),(7,t73021),(8,t73022)])
theorem t39450_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,8,0,0,2,5] [] [] t39450 = true := by
  dsimp only [t39450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73017_ok,t73018_ok,t73019_ok,t73020_ok,t73021_ok,t73022_ok]
  decide +kernel
end Pure12L85
