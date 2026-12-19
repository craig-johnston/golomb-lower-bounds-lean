import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207495 : CertTree := (.conflictDup 4 7 7 11)
theorem t207495_ok : checkTreeNode 12 85 15 [4,1,0,8,3,14,10,12,6,7,2] [] [] t207495 = true := by
  decide +kernel
def t207494 : CertTree := (.conflictDup 1 3 8 11)
theorem t207494_ok : checkTreeNode 12 85 15 [4,1,14,8,3,0,10,12,6,7,2] [] [] t207494 = true := by
  decide +kernel
def t207493 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207493_ok : checkTreeNode 12 85 15 [4,1,0,8,3,0,10,12,6,7,2] [14] [] t207493 = true := by
  decide +kernel
def t200470 : CertTree := (.branch false t207493 [(2,t207494),(5,t207495)])
theorem t200470_ok : checkTreeNode 12 85 14 [4,1,0,8,3,0,10,12,6,7,2] [] [] t200470 = true := by
  dsimp only [t200470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207493_ok,t207494_ok,t207495_ok]
  decide +kernel
def t184137 : CertTree := (.conflictDup 4 6 8 11)
theorem t184137_ok : checkTreeNode 12 85 13 [4,1,0,11,3,12,8,10,6,7,2] [] [] t184137 = true := by
  decide +kernel
def t184136 : CertTree := (.conflictDup 1 3 8 10)
theorem t184136_ok : checkTreeNode 12 85 13 [4,1,12,11,3,0,8,10,6,7,2] [] [] t184136 = true := by
  decide +kernel
def t184135 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184135_ok : checkTreeNode 12 85 13 [4,1,0,11,3,0,8,10,6,7,2] [12] [] t184135 = true := by
  decide +kernel
def t184134 : CertTree := (.advance 8 10 t200470)
theorem t184134_ok : checkTreeNode 12 85 13 [4,1,0,8,3,0,10,12,6,7,2] [] [] t184134 = true := by
  dsimp only [t184134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200470_ok]
  decide +kernel
def t184133 : CertTree := (.conflictDup 4 6 8 11)
theorem t184133_ok : checkTreeNode 12 85 13 [4,1,0,8,3,12,10,0,6,7,2] [] [] t184133 = true := by
  decide +kernel
def t184132 : CertTree := (.conflictDup 1 3 8 10)
theorem t184132_ok : checkTreeNode 12 85 13 [4,1,12,8,3,0,10,0,6,7,2] [] [] t184132 = true := by
  decide +kernel
def t184131 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184131_ok : checkTreeNode 12 85 13 [4,1,0,8,3,0,10,0,6,7,2] [12] [] t184131 = true := by
  decide +kernel
def t184130 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t184130_ok : checkTreeNode 12 85 13 [4,1,0,7,3,0,8,12,6,9,2] [] [] t184130 = true := by
  decide +kernel
def t184129 : CertTree := (.conflictDup 4 6 8 10)
theorem t184129_ok : checkTreeNode 12 85 13 [4,1,0,7,3,12,8,0,6,9,2] [] [] t184129 = true := by
  decide +kernel
def t184128 : CertTree := (.conflictDup 0 3 8 11)
theorem t184128_ok : checkTreeNode 12 85 13 [4,1,12,7,3,0,8,0,6,9,2] [] [] t184128 = true := by
  decide +kernel
def t184127 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184127_ok : checkTreeNode 12 85 13 [4,1,0,7,3,0,8,0,6,9,2] [12] [] t184127 = true := by
  decide +kernel
def t154553 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t154553_ok : checkTreeNode 12 85 12 [4,1,0,0,3,11,8,10,6,7,2] [] [] t154553 = true := by
  decide +kernel
def t154552 : CertTree := (.branch false t184135 [(2,t184136),(5,t184137)])
theorem t154552_ok : checkTreeNode 12 85 12 [4,1,0,11,3,0,8,10,6,7,2] [] [] t154552 = true := by
  dsimp only [t154552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184135_ok,t184136_ok,t184137_ok]
  decide +kernel
def t154551 : CertTree := (.conflictDup 0 3 7 9)
theorem t154551_ok : checkTreeNode 12 85 12 [4,1,11,0,3,0,8,10,6,7,2] [] [] t154551 = true := by
  decide +kernel
def t154550 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t154550_ok : checkTreeNode 12 85 12 [4,1,0,0,3,0,8,10,6,7,2] [11] [] t154550 = true := by
  decide +kernel
def t154549 : CertTree := (.branch false t184131 [(2,t184132),(5,t184133),(7,t184134)])
theorem t154549_ok : checkTreeNode 12 85 12 [4,1,0,8,3,0,10,0,6,7,2] [] [] t154549 = true := by
  dsimp only [t154549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184131_ok,t184132_ok,t184133_ok,t184134_ok]
  decide +kernel
def t154548 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t154548_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,7,11,6,8,2] [] [] t154548 = true := by
  decide +kernel
def t154547 : CertTree := (.conflictDup 4 6 8 10)
theorem t154547_ok : checkTreeNode 12 85 12 [4,1,0,9,3,11,7,0,6,8,2] [] [] t154547 = true := by
  decide +kernel
def t154546 : CertTree := (.conflictDup 0 3 8 11)
theorem t154546_ok : checkTreeNode 12 85 12 [4,1,11,9,3,0,7,0,6,8,2] [] [] t154546 = true := by
  decide +kernel
def t154545 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154545_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,7,0,6,8,2] [11] [] t154545 = true := by
  decide +kernel
def t154544 : CertTree := (.conflictDup 6 8 8 11)
theorem t154544_ok : checkTreeNode 12 85 12 [4,1,8,0,3,0,7,11,6,10,2] [] [] t154544 = true := by
  decide +kernel
def t154543 : CertTree := (.conflictDup 5 7 8 11)
theorem t154543_ok : checkTreeNode 12 85 12 [4,1,8,0,3,11,7,0,6,10,2] [] [] t154543 = true := by
  decide +kernel
def t154542 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t154542_ok : checkTreeNode 12 85 12 [4,1,8,11,3,0,7,0,6,10,2] [] [] t154542 = true := by
  decide +kernel
def t154541 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t154541_ok : checkTreeNode 12 85 12 [4,1,8,0,3,0,7,0,6,10,2] [11] [] t154541 = true := by
  decide +kernel
def t154540 : CertTree := (.branch false t184127 [(2,t184128),(5,t184129),(7,t184130)])
theorem t154540_ok : checkTreeNode 12 85 12 [4,1,0,7,3,0,8,0,6,9,2] [] [] t154540 = true := by
  dsimp only [t154540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184127_ok,t184128_ok,t184129_ok,t184130_ok]
  decide +kernel
def t114634 : CertTree := (.branch false t154550 [(2,t154551),(3,t154552),(5,t154553)])
theorem t114634_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,8,10,6,7,2] [] [] t114634 = true := by
  dsimp only [t114634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154550_ok,t154551_ok,t154552_ok,t154553_ok]
  decide +kernel
def t114633 : CertTree := (.conflictDup 4 6 8 10)
theorem t114633_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,8,0,6,7,2] [] [] t114633 = true := by
  decide +kernel
def t114632 : CertTree := (.conflictDup 3 5 8 10)
theorem t114632_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,8,0,6,7,2] [] [] t114632 = true := by
  decide +kernel
def t114631 : CertTree := (.conflictDup 0 3 8 11)
theorem t114631_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,8,0,6,7,2] [] [] t114631 = true := by
  decide +kernel
def t114630 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114630_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,8,0,6,7,2] [10] [] t114630 = true := by
  decide +kernel
def t114629 : CertTree := (.dual 2 [(1,p 0x3cd18c50e18c4)] [])
theorem t114629_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,0,10,6,7,2] [] [] t114629 = true := by
  decide +kernel
def t114628 : CertTree := (.advance 3 5 t154549)
theorem t114628_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,10,0,6,7,2] [] [] t114628 = true := by
  dsimp only [t114628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154549_ok]
  decide +kernel
def t114627 : CertTree := (.conflictDup 4 6 8 10)
theorem t114627_ok : checkTreeNode 12 85 11 [4,1,0,8,3,10,0,0,6,7,2] [] [] t114627 = true := by
  decide +kernel
def t114626 : CertTree := (.conflictDup 0 3 8 11)
theorem t114626_ok : checkTreeNode 12 85 11 [4,1,10,8,3,0,0,0,6,7,2] [] [] t114626 = true := by
  decide +kernel
def t114625 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t114625_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,0,0,6,7,2] [10] [] t114625 = true := by
  decide +kernel
def t114624 : CertTree := (.branch false t154545 [(2,t154546),(5,t154547),(7,t154548)])
theorem t114624_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,7,0,6,8,2] [] [] t114624 = true := by
  dsimp only [t114624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154545_ok,t154546_ok,t154547_ok,t154548_ok]
  decide +kernel
def t114623 : CertTree := (.branch false t154541 [(3,t154542),(5,t154543),(7,t154544)])
theorem t114623_ok : checkTreeNode 12 85 11 [4,1,8,0,3,0,7,0,6,10,2] [] [] t114623 = true := by
  dsimp only [t114623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154541_ok,t154542_ok,t154543_ok,t154544_ok]
  decide +kernel
def t114622 : CertTree := (.dual 10004 [(938,p 0xb96a48b5205a8e4c831468a41852082902),(312,p 0x172d4922398a2c420c2104),(313,p 0x2e5a923c63142108)] [])
theorem t114622_ok : checkTreeNode 12 85 11 [4,1,8,0,3,0,7,10,6,0,2] [] [] t114622 = true := by
  decide +kernel
def t114621 : CertTree := (.conflictDup 0 3 4 6)
theorem t114621_ok : checkTreeNode 12 85 11 [4,1,8,0,3,10,7,0,6,0,2] [] [] t114621 = true := by
  decide +kernel
def t114620 : CertTree := (.conflictDup 0 3 3 5)
theorem t114620_ok : checkTreeNode 12 85 11 [4,1,8,10,3,0,7,0,6,0,2] [] [] t114620 = true := by
  decide +kernel
def t114619 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t114619_ok : checkTreeNode 12 85 11 [4,1,8,0,3,0,7,0,6,0,2] [10] [] t114619 = true := by
  decide +kernel
def t114618 : CertTree := (.advance 9 11 t154540)
theorem t114618_ok : checkTreeNode 12 85 11 [4,1,0,7,3,0,8,0,6,9,2] [] [] t114618 = true := by
  dsimp only [t114618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154540_ok]
  decide +kernel
def t75470 : CertTree := (.branch false t114630 [(2,t114631),(3,t114632),(5,t114633),(7,t114634)])
theorem t75470_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,8,0,6,7,2] [] [] t75470 = true := by
  dsimp only [t75470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114630_ok,t114631_ok,t114632_ok,t114633_ok,t114634_ok]
  decide +kernel
def t75469 : CertTree := (.branch false t114625 [(2,t114626),(5,t114627),(6,t114628),(7,t114629)])
theorem t75469_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,0,0,6,7,2] [] [] t75469 = true := by
  dsimp only [t75469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114625_ok,t114626_ok,t114627_ok,t114628_ok,t114629_ok]
  decide +kernel
def t75468 : CertTree := (.conflictDup 4 6 9 11)
theorem t75468_ok : checkTreeNode 12 85 10 [4,1,0,0,3,8,0,7,6,9,2] [] [] t75468 = true := by
  decide +kernel
def t75467 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75467_ok : checkTreeNode 12 85 10 [4,1,0,0,3,8,9,7,6,0,2] [] [] t75467 = true := by
  decide +kernel
def t75466 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75466_ok : checkTreeNode 12 85 10 [4,1,0,9,3,8,0,7,6,0,2] [] [] t75466 = true := by
  decide +kernel
def t75465 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t75465_ok : checkTreeNode 12 85 10 [4,1,9,0,3,8,0,7,6,0,2] [] [] t75465 = true := by
  decide +kernel
def t75464 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75464_ok : checkTreeNode 12 85 10 [4,1,0,0,3,8,0,7,6,0,2] [9] [] t75464 = true := by
  decide +kernel
def t75463 : CertTree := (.conflictDup 3 5 9 11)
theorem t75463_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,0,7,6,9,2] [] [] t75463 = true := by
  decide +kernel
def t75462 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75462_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,9,7,6,0,2] [] [] t75462 = true := by
  decide +kernel
def t75461 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75461_ok : checkTreeNode 12 85 10 [4,1,0,8,3,9,0,7,6,0,2] [] [] t75461 = true := by
  decide +kernel
def t75460 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t75460_ok : checkTreeNode 12 85 10 [4,1,9,8,3,0,0,7,6,0,2] [] [] t75460 = true := by
  decide +kernel
def t75459 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t75459_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,0,7,6,0,2] [9] [] t75459 = true := by
  decide +kernel
def t75458 : CertTree := (.conflictDup 6 8 8 11)
theorem t75458_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,7,9,6,8,2] [] [] t75458 = true := by
  decide +kernel
def t75457 : CertTree := (.conflictDup 5 7 8 11)
theorem t75457_ok : checkTreeNode 12 85 10 [4,1,0,0,3,9,7,0,6,8,2] [] [] t75457 = true := by
  decide +kernel
def t75456 : CertTree := (.advance 9 11 t114624)
theorem t75456_ok : checkTreeNode 12 85 10 [4,1,0,9,3,0,7,0,6,8,2] [] [] t75456 = true := by
  dsimp only [t75456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114624_ok]
  decide +kernel
def t75455 : CertTree := (.conflictDup 1 3 9 11)
theorem t75455_ok : checkTreeNode 12 85 10 [4,1,9,0,3,0,7,0,6,8,2] [] [] t75455 = true := by
  decide +kernel
def t75454 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75454_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,7,0,6,8,2] [9] [] t75454 = true := by
  decide +kernel
def t75453 : CertTree := (.conflictDup 3 5 9 11)
theorem t75453_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,7,0,6,9,2] [] [] t75453 = true := by
  decide +kernel
def t75452 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75452_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,7,9,6,0,2] [] [] t75452 = true := by
  decide +kernel
def t75451 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75451_ok : checkTreeNode 12 85 10 [4,1,0,8,3,9,7,0,6,0,2] [] [] t75451 = true := by
  decide +kernel
def t75450 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t75450_ok : checkTreeNode 12 85 10 [4,1,9,8,3,0,7,0,6,0,2] [] [] t75450 = true := by
  decide +kernel
def t75449 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75449_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,7,0,6,0,2] [9] [] t75449 = true := by
  decide +kernel
def t75448 : CertTree := (.branch false t114619 [(3,t114620),(5,t114621),(7,t114622),(9,t114623)])
theorem t75448_ok : checkTreeNode 12 85 10 [4,1,8,0,3,0,7,0,6,0,2] [] [] t75448 = true := by
  dsimp only [t75448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114619_ok,t114620_ok,t114621_ok,t114622_ok,t114623_ok]
  decide +kernel
def t75447 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t75447_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,0,8,6,9,2] [] [] t75447 = true := by
  decide +kernel
def t75446 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75446_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,9,8,6,0,2] [] [] t75446 = true := by
  decide +kernel
def t75445 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75445_ok : checkTreeNode 12 85 10 [4,1,0,9,3,7,0,8,6,0,2] [] [] t75445 = true := by
  decide +kernel
def t75444 : CertTree := (.conflictDup 0 3 7 9)
theorem t75444_ok : checkTreeNode 12 85 10 [4,1,9,0,3,7,0,8,6,0,2] [] [] t75444 = true := by
  decide +kernel
def t75443 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75443_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,0,8,6,0,2] [9] [] t75443 = true := by
  decide +kernel
def t75442 : CertTree := (.advance 3 5 t114618)
theorem t75442_ok : checkTreeNode 12 85 10 [4,1,0,7,3,0,8,0,6,9,2] [] [] t75442 = true := by
  dsimp only [t75442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114618_ok]
  decide +kernel
def t75441 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75441_ok : checkTreeNode 12 85 10 [4,1,0,7,3,0,8,9,6,0,2] [] [] t75441 = true := by
  decide +kernel
def t75440 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75440_ok : checkTreeNode 12 85 10 [4,1,0,7,3,9,8,0,6,0,2] [] [] t75440 = true := by
  decide +kernel
def t75439 : CertTree := (.conflictDup 1 3 3 5)
theorem t75439_ok : checkTreeNode 12 85 10 [4,1,9,7,3,0,8,0,6,0,2] [] [] t75439 = true := by
  decide +kernel
def t75438 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75438_ok : checkTreeNode 12 85 10 [4,1,0,7,3,0,8,0,6,0,2] [9] [] t75438 = true := by
  decide +kernel
def t40614 : CertTree := (.dual 4 [(1,p 0x1134631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t40614_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,8,6,7,2] [] [] t40614 = true := by
  decide +kernel
def t40613 : CertTree := (.advance 9 11 t75470)
theorem t40613_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,8,0,6,7,2] [] [] t40613 = true := by
  dsimp only [t40613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75470_ok]
  decide +kernel
def t40612 : CertTree := (.dual 10001 [(1429,p 0x4d11ce60e728b1c318818c2),(1428,p 0x4c739c58e18c4),(1429,p 0x44739c58e18c4),(1428,p 0x44739c2108)] [])
theorem t40612_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,0,0,6,7,2] [] [] t40612 = true := by
  decide +kernel
def t40611 : CertTree := (.advance 9 11 t75469)
theorem t40611_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,0,0,6,7,2] [] [] t40611 = true := by
  dsimp only [t40611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75469_ok]
  decide +kernel
def t40610 : CertTree := (.conflictDup 1 3 9 11)
theorem t40610_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,0,0,6,7,2] [] [] t40610 = true := by
  decide +kernel
def t40609 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t40609_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,0,6,7,2] [8] [] t40609 = true := by
  decide +kernel
def t40608 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t40608_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,7,6,8,2] [] [] t40608 = true := by
  decide +kernel
def t40607 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40607_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,8,7,6,0,2] [] [] t40607 = true := by
  decide +kernel
def t40606 : CertTree := (.branch false t75464 [(2,t75465),(3,t75466),(6,t75467),(9,t75468)])
theorem t40606_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,0,7,6,0,2] [] [] t40606 = true := by
  dsimp only [t40606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75464_ok,t75465_ok,t75466_ok,t75467_ok,t75468_ok]
  decide +kernel
def t40605 : CertTree := (.branch false t75459 [(2,t75460),(5,t75461),(6,t75462),(9,t75463)])
theorem t40605_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,0,7,6,0,2] [] [] t40605 = true := by
  dsimp only [t40605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75459_ok,t75460_ok,t75461_ok,t75462_ok,t75463_ok]
  decide +kernel
def t40604 : CertTree := (.conflictDup 0 3 7 9)
theorem t40604_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,0,7,6,0,2] [] [] t40604 = true := by
  decide +kernel
def t40603 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t40603_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,7,6,0,2] [8] [] t40603 = true := by
  decide +kernel
def t40602 : CertTree := (.branch false t75454 [(2,t75455),(3,t75456),(5,t75457),(7,t75458)])
theorem t40602_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,7,0,6,8,2] [] [] t40602 = true := by
  dsimp only [t40602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75454_ok,t75455_ok,t75456_ok,t75457_ok,t75458_ok]
  decide +kernel
def t40601 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40601_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,7,8,6,0,2] [] [] t40601 = true := by
  decide +kernel
def t40600 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t40600_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,7,0,6,0,2] [] [] t40600 = true := by
  decide +kernel
def t40599 : CertTree := (.branch false t75449 [(2,t75450),(5,t75451),(7,t75452),(9,t75453)])
theorem t40599_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,7,0,6,0,2] [] [] t40599 = true := by
  dsimp only [t40599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75449_ok,t75450_ok,t75451_ok,t75452_ok,t75453_ok]
  decide +kernel
def t40598 : CertTree := (.advance 1 3 t75448)
theorem t40598_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,7,0,6,0,2] [] [] t40598 = true := by
  dsimp only [t40598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75448_ok]
  decide +kernel
def t40597 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40597_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,7,0,6,0,2] [8] [] t40597 = true := by
  decide +kernel
def t40596 : CertTree := (.conflictDup 4 6 9 11)
theorem t40596_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,0,0,6,8,2] [] [] t40596 = true := by
  decide +kernel
def t40595 : CertTree := (.branch false t75443 [(2,t75444),(3,t75445),(6,t75446),(9,t75447)])
theorem t40595_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,0,8,6,0,2] [] [] t40595 = true := by
  dsimp only [t40595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75443_ok,t75444_ok,t75445_ok,t75446_ok,t75447_ok]
  decide +kernel
def t40594 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t40594_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,8,0,6,0,2] [] [] t40594 = true := by
  decide +kernel
def t40593 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t40593_ok : checkTreeNode 12 85 9 [4,1,0,8,3,7,0,0,6,0,2] [] [] t40593 = true := by
  decide +kernel
def t40592 : CertTree := (.dual 20 [(1,p 0x172d492e992730939478c41862083102),(7,p 0x5a9444739c2108),(3,p 0x2239ce)] [])
theorem t40592_ok : checkTreeNode 12 85 9 [4,1,8,0,3,7,0,0,6,0,2] [] [] t40592 = true := by
  decide +kernel
def t40591 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t40591_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,0,0,6,0,2] [8] [] t40591 = true := by
  decide +kernel
def t40590 : CertTree := (.conflictDup 3 5 9 11)
theorem t40590_ok : checkTreeNode 12 85 9 [4,1,0,7,3,0,0,0,6,8,2] [] [] t40590 = true := by
  decide +kernel
def t40589 : CertTree := (.dual 9999 [(833,p 0x172d4916a41544831439882c518828c2),(278,p 0x172d4916a41344731431882c518828c2),(833,p 0x5ca52479a318a)] [])
theorem t40589_ok : checkTreeNode 12 85 9 [4,1,0,7,3,0,0,8,6,0,2] [] [] t40589 = true := by
  decide +kernel
def t40588 : CertTree := (.branch false t75438 [(2,t75439),(5,t75440),(7,t75441),(9,t75442)])
theorem t40588_ok : checkTreeNode 12 85 9 [4,1,0,7,3,0,8,0,6,0,2] [] [] t40588 = true := by
  dsimp only [t40588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75438_ok,t75439_ok,t75440_ok,t75441_ok,t75442_ok]
  decide +kernel
def t40587 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t40587_ok : checkTreeNode 12 85 9 [4,1,0,7,3,8,0,0,6,0,2] [] [] t40587 = true := by
  decide +kernel
def t40586 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t40586_ok : checkTreeNode 12 85 9 [4,1,8,7,3,0,0,0,6,0,2] [] [] t40586 = true := by
  decide +kernel
def t40585 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t40585_ok : checkTreeNode 12 85 9 [4,1,0,7,3,0,0,0,6,0,2] [8] [] t40585 = true := by
  decide +kernel
def t19949 : CertTree := (.branch false t40609 [(2,t40610),(3,t40611),(5,t40612),(6,t40613),(7,t40614)])
theorem t19949_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,0,6,7,2] [] [] t19949 = true := by
  dsimp only [t19949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40609_ok,t40610_ok,t40611_ok,t40612_ok,t40613_ok,t40614_ok]
  decide +kernel
def t19948 : CertTree := (.branch false t40603 [(2,t40604),(3,t40605),(5,t40606),(6,t40607),(9,t40608)])
theorem t19948_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,7,6,0,2] [] [] t19948 = true := by
  dsimp only [t19948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40603_ok,t40604_ok,t40605_ok,t40606_ok,t40607_ok,t40608_ok]
  decide +kernel
def t19947 : CertTree := (.branch false t40597 [(2,t40598),(3,t40599),(5,t40600),(7,t40601),(9,t40602)])
theorem t19947_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,7,0,6,0,2] [] [] t19947 = true := by
  dsimp only [t19947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40597_ok,t40598_ok,t40599_ok,t40600_ok,t40601_ok,t40602_ok]
  decide +kernel
def t19946 : CertTree := (.branch false t40591 [(2,t40592),(3,t40593),(6,t40594),(7,t40595),(9,t40596)])
theorem t19946_ok : checkTreeNode 12 85 8 [4,1,0,0,3,7,0,0,6,0,2] [] [] t19946 = true := by
  dsimp only [t19946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40591_ok,t40592_ok,t40593_ok,t40594_ok,t40595_ok,t40596_ok]
  decide +kernel
def t19945 : CertTree := (.branch false t40585 [(2,t40586),(5,t40587),(6,t40588),(7,t40589),(9,t40590)])
theorem t19945_ok : checkTreeNode 12 85 8 [4,1,0,7,3,0,0,0,6,0,2] [] [] t19945 = true := by
  dsimp only [t19945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40585_ok,t40586_ok,t40587_ok,t40588_ok,t40589_ok,t40590_ok]
  decide +kernel
def t19944 : CertTree := (.dual 10000 [(556,p 0x2e5a925d344831468a41852082902),(555,p 0x2e5a925d344731468a41852082902),(1111,p 0x2d4a2279a318a),(556,p 0xb52889e318c),(1111,p 0x39ce)] [])
theorem t19944_ok : checkTreeNode 12 85 8 [4,1,7,0,3,0,0,0,6,0,2] [] [] t19944 = true := by
  decide +kernel
def t19943 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t19943_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,0,6,0,2] [7] [] t19943 = true := by
  decide +kernel
def t9128 : CertTree := (.dual 40 [(1,p 0x5d75d320e61e68c41862082902),(4,p 0x5d74d120e61a58841842082102),(8,p 0x5d34cf1ce61a2108),(1,p 0x5d344f1ce61a2108)] [])
theorem t9128_ok : checkTreeNode 12 85 7 [4,1,6,0,0,3,0,0,0,0,2] [] [] t9128 = true := by
  decide +kernel
def t9127 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t9127_ok : checkTreeNode 12 85 7 [4,1,0,0,0,3,0,0,0,0,2] [6] [] t9127 = true := by
  decide +kernel
def t9122 : CertTree := (.branch false t19943 [(2,t19944),(3,t19945),(5,t19946),(6,t19947),(7,t19948),(9,t19949)])
theorem t9122_ok : checkTreeNode 12 85 7 [4,1,0,0,3,0,0,0,6,0,2] [] [] t9122 = true := by
  dsimp only [t9122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19943_ok,t19944_ok,t19945_ok,t19946_ok,t19947_ok,t19948_ok,t19949_ok]
  decide +kernel
end Pure12L85
