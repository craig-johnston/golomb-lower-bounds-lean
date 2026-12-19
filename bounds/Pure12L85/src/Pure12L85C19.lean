import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t163957 : CertTree := (.dual 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] [])
theorem t163957_ok : checkTreeNode 12 85 13 [1,5,0,7,3,0,8,12,2,9,4] [] [] t163957 = true := by
  decide +kernel
def t163956 : CertTree := (.conflictDup 4 6 8 11)
theorem t163956_ok : checkTreeNode 12 85 13 [1,5,0,7,3,12,8,0,2,9,4] [] [] t163956 = true := by
  decide +kernel
def t163955 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t163955_ok : checkTreeNode 12 85 13 [1,5,12,7,3,0,8,0,2,9,4] [] [] t163955 = true := by
  decide +kernel
def t163954 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t163954_ok : checkTreeNode 12 85 13 [1,5,0,7,3,0,8,0,2,9,4] [12] [] t163954 = true := by
  decide +kernel
def t126512 : CertTree := (.branch false t163954 [(2,t163955),(5,t163956),(7,t163957)])
theorem t126512_ok : checkTreeNode 12 85 12 [1,5,0,7,3,0,8,0,2,9,4] [] [] t126512 = true := by
  dsimp only [t126512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163954_ok,t163955_ok,t163956_ok,t163957_ok]
  decide +kernel
def t89468 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89468_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,8,10,2,7,4] [] [] t89468 = true := by
  decide +kernel
def t89467 : CertTree := (.conflictDup 4 6 8 11)
theorem t89467_ok : checkTreeNode 12 85 11 [1,5,0,0,3,10,8,0,2,7,4] [] [] t89467 = true := by
  decide +kernel
def t89466 : CertTree := (.conflictDup 3 5 8 11)
theorem t89466_ok : checkTreeNode 12 85 11 [1,5,0,10,3,0,8,0,2,7,4] [] [] t89466 = true := by
  decide +kernel
def t89465 : CertTree := (.dual 4999 [(156,p 0x2e5a0e3c731468a41852082102),(469,p 0x2a4a0e3c63142908),(1406,p 0x42103463142908)] [])
theorem t89465_ok : checkTreeNode 12 85 11 [1,5,10,0,3,0,8,0,2,7,4] [] [] t89465 = true := by
  decide +kernel
def t89464 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t89464_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,8,0,2,7,4] [10] [] t89464 = true := by
  decide +kernel
def t89463 : CertTree := (.advance 8 10 t126512)
theorem t89463_ok : checkTreeNode 12 85 11 [1,5,0,7,3,0,8,0,2,9,4] [] [] t89463 = true := by
  dsimp only [t89463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126512_ok]
  decide +kernel
def t53504 : CertTree := (.conflictDup 6 8 8 11)
theorem t53504_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,5,9,2,8,4] [] [] t53504 = true := by
  decide +kernel
def t53503 : CertTree := (.conflictDup 4 6 9 11)
theorem t53503_ok : checkTreeNode 12 85 10 [1,6,0,0,3,9,5,0,2,8,4] [] [] t53503 = true := by
  decide +kernel
def t53502 : CertTree := (.conflictDup 3 5 9 11)
theorem t53502_ok : checkTreeNode 12 85 10 [1,6,0,9,3,0,5,0,2,8,4] [] [] t53502 = true := by
  decide +kernel
def t53501 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162906)] [])
theorem t53501_ok : checkTreeNode 12 85 10 [1,6,9,0,3,0,5,0,2,8,4] [] [] t53501 = true := by
  decide +kernel
def t53500 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53500_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,5,0,2,8,4] [9] [] t53500 = true := by
  decide +kernel
def t53499 : CertTree := (.conflictDup 3 5 8 10)
theorem t53499_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,5,0,2,9,4] [] [] t53499 = true := by
  decide +kernel
def t53498 : CertTree := (.conflictDup 3 5 7 9)
theorem t53498_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,5,9,2,0,4] [] [] t53498 = true := by
  decide +kernel
def t53497 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53497_ok : checkTreeNode 12 85 10 [1,6,0,8,3,9,5,0,2,0,4] [] [] t53497 = true := by
  decide +kernel
def t53496 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53496_ok : checkTreeNode 12 85 10 [1,6,9,8,3,0,5,0,2,0,4] [] [] t53496 = true := by
  decide +kernel
def t53495 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53495_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,5,0,2,0,4] [9] [] t53495 = true := by
  decide +kernel
def t53494 : CertTree := (.branch false t89464 [(2,t89465),(3,t89466),(5,t89467),(7,t89468)])
theorem t53494_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,8,0,2,7,4] [] [] t53494 = true := by
  dsimp only [t53494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89464_ok,t89465_ok,t89466_ok,t89467_ok,t89468_ok]
  decide +kernel
def t53493 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t53493_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,7,9,2,8,4] [] [] t53493 = true := by
  decide +kernel
def t53492 : CertTree := (.conflictDup 4 6 9 11)
theorem t53492_ok : checkTreeNode 12 85 10 [1,5,0,0,3,9,7,0,2,8,4] [] [] t53492 = true := by
  decide +kernel
def t53491 : CertTree := (.conflictDup 3 5 9 11)
theorem t53491_ok : checkTreeNode 12 85 10 [1,5,0,9,3,0,7,0,2,8,4] [] [] t53491 = true := by
  decide +kernel
def t53490 : CertTree := (.conflictDup 1 3 8 11)
theorem t53490_ok : checkTreeNode 12 85 10 [1,5,9,0,3,0,7,0,2,8,4] [] [] t53490 = true := by
  decide +kernel
def t53489 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53489_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,7,0,2,8,4] [9] [] t53489 = true := by
  decide +kernel
def t53488 : CertTree := (.conflictDup 3 5 8 10)
theorem t53488_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,7,0,2,9,4] [] [] t53488 = true := by
  decide +kernel
def t53487 : CertTree := (.conflictDup 3 5 7 9)
theorem t53487_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,7,9,2,0,4] [] [] t53487 = true := by
  decide +kernel
def t53486 : CertTree := (.dual 10003 [(93,p 0x5cb524b9683894184a0a34518828c2),(561,p 0x5cb524b968389418420a34518828c2),(94,p 0x5cb524b968389418420a2c518828c2),(841,p 0x5cb5244a101c318818c2),(93,p 0x5cb52418c6),(94,p 0x2e5292)] [])
theorem t53486_ok : checkTreeNode 12 85 10 [1,5,0,8,3,9,7,0,2,0,4] [] [] t53486 = true := by
  decide +kernel
def t53485 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53485_ok : checkTreeNode 12 85 10 [1,5,9,8,3,0,7,0,2,0,4] [] [] t53485 = true := by
  decide +kernel
def t53484 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53484_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,7,0,2,0,4] [9] [] t53484 = true := by
  decide +kernel
def t53483 : CertTree := (.conflictDup 1 3 9 11)
theorem t53483_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,0,2,9,4] [] [] t53483 = true := by
  decide +kernel
def t53482 : CertTree := (.dual 10001 [(417,p 0xb96a48b5205a8e4c831478c41852082902),(833,p 0xb96a48b5205a8e4c831458a41842082102)] [])
theorem t53482_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,9,2,0,4] [] [] t53482 = true := by
  decide +kernel
def t53481 : CertTree := (.dual 40 [(1,p 0xb96a4972d0712830941478e41872083902),(4,p 0xb96a4932507162106),(4,p 0xb96a4932107162106)] [])
theorem t53481_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,7,0,2,0,4] [] [] t53481 = true := by
  decide +kernel
def t53480 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53480_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,7,0,2,0,4] [] [] t53480 = true := by
  decide +kernel
def t53479 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53479_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,0,2,0,4] [9] [] t53479 = true := by
  decide +kernel
def t53478 : CertTree := (.advance 3 5 t89463)
theorem t53478_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,8,0,2,9,4] [] [] t53478 = true := by
  dsimp only [t53478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89463_ok]
  decide +kernel
def t53477 : CertTree := (.dual 10001 [(641,p 0xb96a48b5205a8e4c8314398834518828c2),(513,p 0x5cb5245a902d4726398a2c418820c2),(384,p 0xb528318c)] [])
theorem t53477_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,8,9,2,0,4] [] [] t53477 = true := by
  decide +kernel
def t53476 : CertTree := (.dual 10005 [(222,p 0xb96a4972d0716830a4144a083c718838c2),(445,p 0xb96a4972d0714830941442083c718838c2),(3555,p 0x5294)] [])
theorem t53476_ok : checkTreeNode 12 85 10 [1,5,0,7,3,9,8,0,2,0,4] [] [] t53476 = true := by
  decide +kernel
def t53475 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53475_ok : checkTreeNode 12 85 10 [1,5,9,7,3,0,8,0,2,0,4] [] [] t53475 = true := by
  decide +kernel
def t53474 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53474_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,8,0,2,0,4] [9] [] t53474 = true := by
  decide +kernel
def t53473 : CertTree := (.conflictDup 0 3 9 11)
theorem t53473_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,8,0,2,9,4] [] [] t53473 = true := by
  decide +kernel
def t53472 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831468a41852082902),(834,p 0xb96a48f1cc5162106)] [])
theorem t53472_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,8,9,2,0,4] [] [] t53472 = true := by
  decide +kernel
def t53471 : CertTree := (.conflictDup 1 3 4 6)
theorem t53471_ok : checkTreeNode 12 85 10 [1,5,7,0,3,9,8,0,2,0,4] [] [] t53471 = true := by
  decide +kernel
def t53470 : CertTree := (.conflictDup 1 3 3 5)
theorem t53470_ok : checkTreeNode 12 85 10 [1,5,7,9,3,0,8,0,2,0,4] [] [] t53470 = true := by
  decide +kernel
def t53469 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53469_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,8,0,2,0,4] [9] [] t53469 = true := by
  decide +kernel
def t28460 : CertTree := (.branch false t53500 [(2,t53501),(3,t53502),(5,t53503),(7,t53504)])
theorem t28460_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,0,2,8,4] [] [] t28460 = true := by
  dsimp only [t28460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53500_ok,t53501_ok,t53502_ok,t53503_ok,t53504_ok]
  decide +kernel
def t28459 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t28459_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,8,2,0,4] [] [] t28459 = true := by
  decide +kernel
def t28458 : CertTree := (.dual 10002 [(244,p 0x172d492e5a0e290612828f3c618830c2),(244,p 0x172d492e5a0e250612828f34518828c2),(488,p 0x5cb524992838d1c318818c2),(487,p 0x172d4912840d1c318818c2),(488,p 0x172d4912840b1c318818c2)] [])
theorem t28458_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,5,0,2,0,4] [] [] t28458 = true := by
  decide +kernel
def t28457 : CertTree := (.branch false t53495 [(2,t53496),(5,t53497),(7,t53498),(9,t53499)])
theorem t28457_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,5,0,2,0,4] [] [] t28457 = true := by
  dsimp only [t28457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53495_ok,t53496_ok,t53497_ok,t53498_ok,t53499_ok]
  decide +kernel
def t28456 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t28456_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,5,0,2,0,4] [] [] t28456 = true := by
  decide +kernel
def t28455 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28455_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,5,0,2,0,4] [8] [] t28455 = true := by
  decide +kernel
def t28454 : CertTree := (.conflictDup 0 3 9 11)
theorem t28454_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,0,2,8,4] [] [] t28454 = true := by
  decide +kernel
def t28453 : CertTree := (.dual 40 [(2,p 0x172d4916a4154c831468a41852082902),(2,p 0x172d4916a41344831468a41852082902),(4,p 0xb94a4913463142108),(1,p 0x2d4a1a318a)] [])
theorem t28453_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,8,2,0,4] [] [] t28453 = true := by
  decide +kernel
def t28452 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t28452_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,8,0,2,0,4] [] [] t28452 = true := by
  decide +kernel
def t28451 : CertTree := (.conflictDup 1 3 4 6)
theorem t28451_ok : checkTreeNode 12 85 9 [1,6,5,0,3,8,0,0,2,0,4] [] [] t28451 = true := by
  decide +kernel
def t28450 : CertTree := (.conflictDup 1 3 3 5)
theorem t28450_ok : checkTreeNode 12 85 9 [1,6,5,8,3,0,0,0,2,0,4] [] [] t28450 = true := by
  decide +kernel
def t28449 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t28449_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,0,2,0,4] [8] [] t28449 = true := by
  decide +kernel
def t28448 : CertTree := (.dual 4 [(1,p 0x2678c628d24318818c2)] [])
theorem t28448_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,8,2,7,4] [] [] t28448 = true := by
  decide +kernel
def t28447 : CertTree := (.advance 8 10 t53494)
theorem t28447_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,8,0,2,7,4] [] [] t28447 = true := by
  dsimp only [t28447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53494_ok]
  decide +kernel
def t28446 : CertTree := (.conflictDup 4 6 9 11)
theorem t28446_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,0,0,2,7,4] [] [] t28446 = true := by
  decide +kernel
def t28445 : CertTree := (.conflictDup 3 5 9 11)
theorem t28445_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,0,0,2,7,4] [] [] t28445 = true := by
  decide +kernel
def t28444 : CertTree := (.conflictDup 1 3 8 11)
theorem t28444_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,0,0,2,7,4] [] [] t28444 = true := by
  decide +kernel
def t28443 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t28443_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,0,2,7,4] [8] [] t28443 = true := by
  decide +kernel
def t28442 : CertTree := (.branch false t53489 [(2,t53490),(3,t53491),(5,t53492),(7,t53493)])
theorem t28442_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,0,2,8,4] [] [] t28442 = true := by
  dsimp only [t28442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53489_ok,t53490_ok,t53491_ok,t53492_ok,t53493_ok]
  decide +kernel
def t28441 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t28441_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,8,2,0,4] [] [] t28441 = true := by
  decide +kernel
def t28440 : CertTree := (.dual 10002 [(244,p 0x172d492e5a0e290612828f3c618830c2),(244,p 0x172d492e5a0e250612828f34518828c2),(488,p 0x5cb524992838d1c318818c2),(487,p 0x172d4912840d1c318818c2),(488,p 0x172d4912840b1c318818c2)] [])
theorem t28440_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,7,0,2,0,4] [] [] t28440 = true := by
  decide +kernel
def t28439 : CertTree := (.branch false t53484 [(2,t53485),(5,t53486),(7,t53487),(9,t53488)])
theorem t28439_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,7,0,2,0,4] [] [] t28439 = true := by
  dsimp only [t28439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53484_ok,t53485_ok,t53486_ok,t53487_ok,t53488_ok]
  decide +kernel
def t28438 : CertTree := (.branch false t53479 [(3,t53480),(5,t53481),(7,t53482),(9,t53483)])
theorem t28438_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,7,0,2,0,4] [] [] t28438 = true := by
  dsimp only [t28438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53479_ok,t53480_ok,t53481_ok,t53482_ok,t53483_ok]
  decide +kernel
def t28437 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28437_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,0,2,0,4] [8] [] t28437 = true := by
  decide +kernel
def t28436 : CertTree := (.conflictDup 4 6 8 10)
theorem t28436_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,0,2,8,4] [] [] t28436 = true := by
  decide +kernel
def t28435 : CertTree := (.conflictDup 4 6 7 9)
theorem t28435_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,8,2,0,4] [] [] t28435 = true := by
  decide +kernel
def t28434 : CertTree := (.dual 10002 [(244,p 0x172d492e5a0e290612828f3c618830c2),(244,p 0x172d492e5a0e250612828f34518828c2),(488,p 0x5cb524992838d1c318818c2),(487,p 0x172d4912840d1c318818c2),(488,p 0x172d4912840b1c318818c2)] [])
theorem t28434_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,8,0,2,0,4] [] [] t28434 = true := by
  decide +kernel
def t28433 : CertTree := (.dual 9998 [(156,p 0x172d492eb92730939439c834618830c2),(625,p 0x172d492ea92730939439c834618830c2),(625,p 0x2e5a924c739c18c6),(625,p 0x5ca52439ce)] [])
theorem t28433_ok : checkTreeNode 12 85 9 [1,5,0,8,3,7,0,0,2,0,4] [] [] t28433 = true := by
  decide +kernel
def t28432 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t28432_ok : checkTreeNode 12 85 9 [1,5,8,0,3,7,0,0,2,0,4] [] [] t28432 = true := by
  decide +kernel
def t28431 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28431_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,0,2,0,4] [8] [] t28431 = true := by
  decide +kernel
def t28430 : CertTree := (.conflictDup 3 5 8 10)
theorem t28430_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,0,2,8,4] [] [] t28430 = true := by
  decide +kernel
def t28429 : CertTree := (.conflictDup 3 5 7 9)
theorem t28429_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,8,2,0,4] [] [] t28429 = true := by
  decide +kernel
def t28428 : CertTree := (.branch false t53474 [(2,t53475),(5,t53476),(7,t53477),(9,t53478)])
theorem t28428_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,8,0,2,0,4] [] [] t28428 = true := by
  dsimp only [t28428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53474_ok,t53475_ok,t53476_ok,t53477_ok,t53478_ok]
  decide +kernel
def t28427 : CertTree := (.dual 9998 [(156,p 0x172d492eb92730939439c834618830c2),(625,p 0x172d492ea92730939439c834618830c2),(625,p 0x2e5a924c739c18c6),(625,p 0x5ca52439ce)] [])
theorem t28427_ok : checkTreeNode 12 85 9 [1,5,0,7,3,8,0,0,2,0,4] [] [] t28427 = true := by
  decide +kernel
def t28426 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28426_ok : checkTreeNode 12 85 9 [1,5,8,7,3,0,0,0,2,0,4] [] [] t28426 = true := by
  decide +kernel
def t28425 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28425_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,0,2,0,4] [8] [] t28425 = true := by
  decide +kernel
def t28424 : CertTree := (.conflictDup 1 3 9 11)
theorem t28424_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,0,2,8,4] [] [] t28424 = true := by
  decide +kernel
def t28423 : CertTree := (.dual 20 [(2,p 0x172d4916a4154c831468a41852082902),(1,p 0x172d4916a4113463142908),(2,p 0x318c)] [])
theorem t28423_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,8,2,0,4] [] [] t28423 = true := by
  decide +kernel
def t28422 : CertTree := (.branch false t53469 [(3,t53470),(5,t53471),(7,t53472),(9,t53473)])
theorem t28422_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,8,0,2,0,4] [] [] t28422 = true := by
  dsimp only [t28422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53469_ok,t53470_ok,t53471_ok,t53472_ok,t53473_ok]
  decide +kernel
def t28421 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t28421_ok : checkTreeNode 12 85 9 [1,5,7,0,3,8,0,0,2,0,4] [] [] t28421 = true := by
  decide +kernel
def t28420 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28420_ok : checkTreeNode 12 85 9 [1,5,7,8,3,0,0,0,2,0,4] [] [] t28420 = true := by
  decide +kernel
def t28419 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t28419_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,0,2,0,4] [8] [] t28419 = true := by
  decide +kernel
def t14346 : CertTree := (.conflictDup 6 8 8 11)
theorem t14346_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,7,2,6,4] [] [] t14346 = true := by
  decide +kernel
def t14345 : CertTree := (.conflictDup 4 6 9 11)
theorem t14345_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,5,0,2,6,4] [] [] t14345 = true := by
  decide +kernel
def t14344 : CertTree := (.conflictDup 3 5 9 11)
theorem t14344_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,5,0,2,6,4] [] [] t14344 = true := by
  decide +kernel
def t14343 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t14343_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,5,0,2,6,4] [] [] t14343 = true := by
  decide +kernel
def t14342 : CertTree := (.conflictDup 0 2 8 10)
theorem t14342_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,5,0,2,6,4] [] [] t14342 = true := by
  decide +kernel
def t14341 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14341_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,0,2,6,4] [7] [] t14341 = true := by
  decide +kernel
def t14340 : CertTree := (.branch false t28455 [(2,t28456),(3,t28457),(5,t28458),(7,t28459),(9,t28460)])
theorem t14340_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,5,0,2,0,4] [] [] t14340 = true := by
  dsimp only [t14340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28455_ok,t28456_ok,t28457_ok,t28458_ok,t28459_ok,t28460_ok]
  decide +kernel
def t14339 : CertTree := (.branch false t28449 [(3,t28450),(5,t28451),(6,t28452),(7,t28453),(9,t28454)])
theorem t14339_ok : checkTreeNode 12 85 8 [1,6,5,0,3,0,0,0,2,0,4] [] [] t14339 = true := by
  dsimp only [t14339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28449_ok,t28450_ok,t28451_ok,t28452_ok,t28453_ok,t28454_ok]
  decide +kernel
def t14338 : CertTree := (.branch false t28443 [(2,t28444),(3,t28445),(5,t28446),(6,t28447),(7,t28448)])
theorem t14338_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,0,2,7,4] [] [] t14338 = true := by
  dsimp only [t14338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28443_ok,t28444_ok,t28445_ok,t28446_ok,t28447_ok,t28448_ok]
  decide +kernel
def t14337 : CertTree := (.dual 10001 [(282,p 0x2e5a922d482e992628f34518828c2),(141,p 0x2e5a922d482e990628f34518828c2),(281,p 0x2e5a922d482a990628d34518828c2),(423,p 0x2e5a922d482678e628d24318818c2),(422,p 0x2e5a9229481e68c628b1c318818c2)] [])
theorem t14337_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,7,2,0,4] [] [] t14337 = true := by
  decide +kernel
def t14336 : CertTree := (.branch false t28437 [(2,t28438),(3,t28439),(5,t28440),(7,t28441),(9,t28442)])
theorem t14336_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,7,0,2,0,4] [] [] t14336 = true := by
  dsimp only [t14336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28437_ok,t28438_ok,t28439_ok,t28440_ok,t28441_ok,t28442_ok]
  decide +kernel
def t14335 : CertTree := (.branch false t28431 [(2,t28432),(3,t28433),(6,t28434),(7,t28435),(9,t28436)])
theorem t14335_ok : checkTreeNode 12 85 8 [1,5,0,0,3,7,0,0,2,0,4] [] [] t14335 = true := by
  dsimp only [t14335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28431_ok,t28432_ok,t28433_ok,t28434_ok,t28435_ok,t28436_ok]
  decide +kernel
def t14334 : CertTree := (.branch false t28425 [(2,t28426),(5,t28427),(6,t28428),(7,t28429),(9,t28430)])
theorem t14334_ok : checkTreeNode 12 85 8 [1,5,0,7,3,0,0,0,2,0,4] [] [] t14334 = true := by
  dsimp only [t14334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28425_ok,t28426_ok,t28427_ok,t28428_ok,t28429_ok,t28430_ok]
  decide +kernel
def t14333 : CertTree := (.branch false t28419 [(3,t28420),(5,t28421),(6,t28422),(7,t28423),(9,t28424)])
theorem t14333_ok : checkTreeNode 12 85 8 [1,5,7,0,3,0,0,0,2,0,4] [] [] t14333 = true := by
  dsimp only [t14333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28419_ok,t28420_ok,t28421_ok,t28422_ok,t28423_ok,t28424_ok]
  decide +kernel
def t14332 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t14332_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,0,2,0,4] [7] [] t14332 = true := by
  decide +kernel
def t6631 : CertTree := (.branch false t14341 [(1,t14342),(2,t14343),(3,t14344),(5,t14345),(7,t14346)])
theorem t6631_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,0,2,6,4] [] [] t6631 = true := by
  dsimp only [t6631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14341_ok,t14342_ok,t14343_ok,t14344_ok,t14345_ok,t14346_ok]
  decide +kernel
def t6630 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6630_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,6,2,0,4] [] [] t6630 = true := by
  decide +kernel
def t6629 : CertTree := (.dual 10003 [(93,p 0x2e5a925cb41c4a0c25051e6962882),(561,p 0x2e5a925cb41c4a0c21051e6962882),(94,p 0x2e5a925cb41c4a0c21051e5962882),(841,p 0x2e5a9225081638e1882),(93,p 0x172d491638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t6629_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,5,0,2,0,4] [] [] t6629 = true := by
  decide +kernel
def t6628 : CertTree := (.dual 10000 [(909,p 0x2e5a925cb41c99062873107962882),(1364,p 0x2d4a0a1082)] [])
theorem t6628_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,5,0,2,0,4] [] [] t6628 = true := by
  decide +kernel
def t6627 : CertTree := (.dual 9998 [(256,p 0x2e5a925cb41c992628f1883162882),(770,p 0x2e5a9254941c78e628b14830e1882),(1025,p 0x2e5a924c841c78e628b14830e1882)] [])
theorem t6627_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,5,0,2,0,4] [] [] t6627 = true := by
  decide +kernel
def t6626 : CertTree := (.advance 0 2 t14340)
theorem t6626_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,5,0,2,0,4] [] [] t6626 = true := by
  dsimp only [t6626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14340_ok]
  decide +kernel
def t6625 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6625_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,0,2,0,4] [6] [] t6625 = true := by
  decide +kernel
def t6624 : CertTree := (.dual 10000 [(526,p 0xba678e628d14830e1882),(658,p 0xba678e628b14830e1882),(263,p 0xa9e78e628b14830e1882),(527,p 0x99e78e628b14830e1882),(263,p 0x99e78c628b14830e1882),(263,p 0x2679e318a14840e1882)] [])
theorem t6624_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,0,2,6,4] [] [] t6624 = true := by
  decide +kernel
def t6623 : CertTree := (.dual 10003 [(179,p 0x2e5a922d482e992628d1883162882),(535,p 0x2e5a922d4826992628d1883162882),(715,p 0x2e5a922d482678c628b14830e1882),(357,p 0x2e52923cd18c50e1882)] [])
theorem t6623_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,6,2,0,4] [] [] t6623 = true := by
  decide +kernel
def t6622 : CertTree := (.dual 9998 [(256,p 0x2e5a925cb41c992628f1883162882),(770,p 0x2e5a9254941c78e628b14830e1882),(1025,p 0x2e5a924c841c78e628b14830e1882)] [])
theorem t6622_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,6,0,2,0,4] [] [] t6622 = true := by
  decide +kernel
def t6621 : CertTree := (.dual 5000 [(105,p 0x2e5a925d72ce616728f1c831a3082),(147,p 0x2e5a925d524e612728f18831a3082),(105,p 0x2e5a925d31ce60e728d14830e1882),(21,p 0x2e5a925511ce60e728d14830e1882),(494,p 0x5cb52499e39cc14840e1882)] [])
theorem t6621_ok : checkTreeNode 12 85 7 [1,0,5,0,3,6,0,0,2,0,4] [] [] t6621 = true := by
  decide +kernel
def t6620 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t6620_ok : checkTreeNode 12 85 7 [1,0,5,6,3,0,0,0,2,0,4] [] [] t6620 = true := by
  decide +kernel
def t6619 : CertTree := (.advance 0 2 t14339)
theorem t6619_ok : checkTreeNode 12 85 7 [1,6,5,0,3,0,0,0,2,0,4] [] [] t6619 = true := by
  dsimp only [t6619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14339_ok]
  decide +kernel
def t6618 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t6618_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,0,2,0,4] [6] [] t6618 = true := by
  decide +kernel
def t6617 : CertTree := (.branch false t14332 [(2,t14333),(3,t14334),(5,t14335),(6,t14336),(7,t14337),(9,t14338)])
theorem t6617_ok : checkTreeNode 12 85 7 [1,5,0,0,3,0,0,0,2,0,4] [] [] t6617 = true := by
  dsimp only [t6617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14332_ok,t14333_ok,t14334_ok,t14335_ok,t14336_ok,t14337_ok,t14338_ok]
  decide +kernel
def t6616 : CertTree := (.dual 10 [(2,p 0xa92838f1cc51a58e1882),(1,p 0xa1082)] [])
theorem t6616_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,0,2,6,5] [] [] t6616 = true := by
  decide +kernel
def t6615 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6615_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,6,2,0,5] [] [] t6615 = true := by
  decide +kernel
def t6614 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6614_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,4,0,2,0,5] [] [] t6614 = true := by
  decide +kernel
def t6613 : CertTree := (.dual 10000 [(909,p 0x2e5a925cb41c99062873107962882),(1364,p 0x2d4a0a1082)] [])
theorem t6613_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,4,0,2,0,5] [] [] t6613 = true := by
  decide +kernel
def t6612 : CertTree := (.dual 10000 [(408,p 0x2e5a925cb41c990628f1883162882),(306,p 0x2e5a924c941c78e628b1483122082),(1021,p 0x2e5a924c941c78e628b10830e1882),(204,p 0xb96a48842078c628b10830e1882)] [])
theorem t6612_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,4,0,2,0,5] [] [] t6612 = true := by
  decide +kernel
def t6611 : CertTree := (.dual 10000 [(714,p 0x2e5a925cb41c990628f34518828c2),(715,p 0x2e5a924c841c78e628b24318818c2),(1428,p 0x5294)] [])
theorem t6611_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,4,0,2,0,5] [] [] t6611 = true := by
  decide +kernel
def t6610 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6610_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,0,2,0,5] [6] [] t6610 = true := by
  decide +kernel
def t2504 : CertTree := (.dual 10002 [(1667,p 0x174cf1cc51a58e1882),(833,p 0x3cd18c51238a1082),(833,p 0x1ce71238a1082)] [])
theorem t2504_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,0,2,5,4] [] [] t2504 = true := by
  decide +kernel
def t2503 : CertTree := (.dual 10002 [(612,p 0x5cb5245a905d324c51a6962882),(204,p 0x5cb5245a9055324c51a6962882),(613,p 0x5cb5245a9044d18c51a38e1882)] [])
theorem t2503_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,5,2,0,4] [] [] t2503 = true := by
  decide +kernel
def t2502 : CertTree := (.branch false t6625 [(1,t6626),(2,t6627),(3,t6628),(5,t6629),(7,t6630),(9,t6631)])
theorem t2502_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,5,0,2,0,4] [] [] t2502 = true := by
  dsimp only [t2502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6625_ok,t6626_ok,t6627_ok,t6628_ok,t6629_ok,t6630_ok,t6631_ok]
  decide +kernel
def t2501 : CertTree := (.dual 10005 [(444,p 0x5cb524bae51cc24e51e69a3082),(112,p 0x5cb524baa49cc24e51a69a3082),(777,p 0x5cb524a9e39cc1ce51a38e1882),(223,p 0x5cb52499e39cc1ce51638e1882),(111,p 0xb96a4931ce71238e1882)] [])
theorem t2501_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,0,0,2,0,4] [] [] t2501 = true := by
  decide +kernel
def t2500 : CertTree := (.dual 10004 [(455,p 0x5cb524bae99062873106962882),(606,p 0x5cb524ba688e62873105962882),(101,p 0xb96a4933cd18c50a1082),(353,p 0xb96a4913cd18c50a1082),(101,p 0x2e5a9244f18c60a1082),(101,p 0x2e529244f18c60a1082),(101,p 0x16a50f18c60a1082)] [])
theorem t2500_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,0,0,2,0,4] [] [] t2500 = true := by
  decide +kernel
def t2499 : CertTree := (.branch false t6618 [(1,t6619),(3,t6620),(5,t6621),(6,t6622),(7,t6623),(9,t6624)])
theorem t2499_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,0,0,2,0,4] [] [] t2499 = true := by
  dsimp only [t2499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6618_ok,t6619_ok,t6620_ok,t6621_ok,t6622_ok,t6623_ok,t6624_ok]
  decide +kernel
def t2498 : CertTree := (.advance 0 2 t6617)
theorem t2498_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,0,0,2,0,4] [] [] t2498 = true := by
  dsimp only [t2498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6617_ok]
  decide +kernel
def t2497 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t2497_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,0,2,0,4] [5] [] t2497 = true := by
  decide +kernel
def t2496 : CertTree := (.branch false t6610 [(1,t6611),(2,t6612),(3,t6613),(5,t6614),(7,t6615),(9,t6616)])
theorem t2496_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,2,0,5] [] [] t2496 = true := by
  dsimp only [t2496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6610_ok,t6611_ok,t6612_ok,t6613_ok,t6614_ok,t6615_ok,t6616_ok]
  decide +kernel
def t2495 : CertTree := (.dual 9999 [(288,p 0xb96b50b5a4b96839320c51e6962882),(385,p 0xb96b50b5a4b9683931cc51e5962882),(385,p 0xb96b50b5a4992838f1cc51648e1882),(480,p 0xb96b50b5a4990838f1cc51648e1882),(193,p 0x172d6a16b48f18c51638a1082),(384,p 0x2d6b0a1082)] [])
theorem t2495_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,2,5,0] [] [] t2495 = true := by
  decide +kernel
def t2494 : CertTree := (.dual 48 [(2,p 0xbae5a922d4816a39320c51e6962882),(1,p 0x5d72d4916a4111cc51a5922082),(2,p 0x5d72d4916a4111cc51a4922082),(3,p 0x2eb96a48f18c51638e1882),(1,p 0x5cb528318c10840a1082),(15,p 0x5ad6)] [])
theorem t2494_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,5,2,0,0] [] [] t2494 = true := by
  decide +kernel
def t2493 : CertTree := (.dual 10000 [(288,p 0xbae5a925cb41c4a0c21051e6962882),(385,p 0x5d72d492e5a0e25061e5962882),(385,p 0x2eb96a49325071648e1882),(480,p 0x2eb96a49321071648e1882),(193,p 0x5d72d491638a1082),(384,p 0x17294a0a1082)] [])
theorem t2493_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,4,0,2,0,0] [] [] t2493 = true := by
  decide +kernel
def t2492 : CertTree := (.dual 10000 [(288,p 0xbae5a925cb41c99062873106962882),(385,p 0xbae5a925cb41c98e62873105962882),(385,p 0x5d72d49264a0e3c731448e1882),(480,p 0x5d72d4926420e3c731448e1882),(193,p 0xbae5a923c631438a1082),(384,p 0x17294a0a1082)] [])
theorem t2492_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,4,0,2,0,0] [] [] t2492 = true := by
  decide +kernel
def t2491 : CertTree := (.dual 10000 [(288,p 0xbae5a925cb41c990628f1883162882),(385,p 0xbae5a925cb41c98e628f1483162882),(385,p 0xbae5a924c941c78e628b10830e1882),(480,p 0xbae5a924c841c78e628b10830e1882),(193,p 0x5d72d491e318a14840a1082),(384,p 0x17294a0a1082)] [])
theorem t2491_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,4,0,2,0,0] [] [] t2491 = true := by
  decide +kernel
def t2490 : CertTree := (.dual 25 [(1,p 0xbae5a925cb41c990628f2c518828c2),(1,p 0xbae5a925ca41c890628f2c518828c2),(1,p 0xbae5a924c841c78e628b24318818c2),(1,p 0xbae5a9244841c78e628b1c318818c2),(2,p 0x2e5294)] [])
theorem t2490_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,4,0,2,0,0] [] [] t2490 = true := by
  decide +kernel
def t2489 : CertTree := (.dual 48 [(2,p 0x175cb524b96839320c51e6962882),(1,p 0x175cb524b9283911cc51a5922082),(2,p 0x175cb524b9083911cc51a4922082),(3,p 0x175cb524890838f18c51638e1882),(1,p 0xb96a508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t2489_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,2,0,0] [5] [] t2489 = true := by
  decide +kernel
def t764 : CertTree := (.branch false t2497 [(1,t2498),(2,t2499),(3,t2500),(5,t2501),(6,t2502),(7,t2503),(9,t2504)])
theorem t764_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,0,2,0,4] [] [] t764 = true := by
  dsimp only [t764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2497_ok,t2498_ok,t2499_ok,t2500_ok,t2501_ok,t2502_ok,t2503_ok,t2504_ok]
  decide +kernel
def t763 : CertTree := (.dual 10001 [(1045,p 0x172d6a16b49754f1cc51a58e1882),(298,p 0x172d6a16b49544f1cc51658e1882),(150,p 0x172d6a16b4933cf1cc51658e1882),(298,p 0x172d6a16b4933cf1cc51638e1882),(224,p 0x172d6a16b4913cd18c51638e1882),(373,p 0x172d6a16b4913cd18c51638a1082),(597,p 0x172d6a16b48f18c61638a1082)] [])
theorem t763_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,0,2,4,0] [] [] t763 = true := by
  decide +kernel
def t762 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d320c51a5922082),(1072,p 0x175cb5245a904d11cc51a5922082),(357,p 0xb94a50d18c50a1082),(357,p 0x17294a0a1082)] [])
theorem t762_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,4,2,0,0] [] [] t762 = true := by
  decide +kernel
def t761 : CertTree := (.branch false t2489 [(1,t2490),(2,t2491),(3,t2492),(5,t2493),(7,t2494),(9,t2495),(10,t2496)])
theorem t761_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,4,0,2,0,0] [] [] t761 = true := by
  dsimp only [t761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2489_ok,t2490_ok,t2491_ok,t2492_ok,t2493_ok,t2494_ok,t2495_ok,t2496_ok]
  decide +kernel
def t760 : CertTree := (.dual 10006 [(167,p 0x175cb524bae59cc2ce51e69a3082),(389,p 0x175cb524baa49cc24e51e69a3082),(833,p 0x175cb524a9e39cc1ce51a38e1882),(278,p 0xbae5a924cf1ce61238e1882)] [])
theorem t760_ok : checkTreeNode 12 85 5 [1,0,0,0,3,4,0,0,2,0,0] [] [] t760 = true := by
  decide +kernel
def t759 : CertTree := (.dual 10000 [(526,p 0x175cb524baa98e62873105922082),(790,p 0x175cb524ba678e62873105922082),(131,p 0x175cb524aa278c62863104922082),(132,p 0x2eb96a48f18c60a1082),(395,p 0x2e529418c60a1082)] [])
theorem t759_ok : checkTreeNode 12 85 5 [1,0,0,4,3,0,0,0,2,0,0] [] [] t759 = true := by
  decide +kernel
def t758 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t758_ok : checkTreeNode 12 85 5 [1,0,4,0,3,0,0,0,2,0,0] [] [] t758 = true := by
  decide +kernel
def t757 : CertTree := (.dual 10000 [(588,p 0x175cb524bae992628f34518828c2),(196,p 0x175cb524baa78e628f2c518828c2),(785,p 0x175cb52499e78c628b1c318818c2),(784,p 0x2e5294),(3137,p 0x5ad6)] [])
theorem t757_ok : checkTreeNode 12 85 5 [1,4,0,0,3,0,0,0,2,0,0] [] [] t757 = true := by
  decide +kernel
def t756 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d320c51e6962882),(1,p 0x2eb96a4974d11cc51a5922082),(2,p 0x2eb96a4974511cc51a4922082),(3,p 0x2eb96a49144f18c51638e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t756_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,0,2,0,0] [4] [] t756 = true := by
  decide +kernel
def t134 : CertTree := (.branch false t756 [(1,t757),(2,t758),(3,t759),(5,t760),(6,t761),(7,t762),(9,t763),(10,t764)])
theorem t134_ok : checkTreeNode 12 85 4 [1,0,0,0,3,0,0,0,2,0,0] [] [] t134 = true := by
  dsimp only [t134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t756_ok,t757_ok,t758_ok,t759_ok,t760_ok,t761_ok,t762_ok,t763_ok,t764_ok]
  decide +kernel
end Pure12L85
