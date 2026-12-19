import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205550 : CertTree := (.conflictDup 0 3 7 9)
theorem t205550_ok : checkTreeNode 12 85 15 [1,5,12,8,0,3,7,14,4,9,2] [] [] t205550 = true := by
  decide +kernel
def t205549 : CertTree := (.conflictDup 1 3 4 6)
theorem t205549_ok : checkTreeNode 12 85 15 [1,5,12,8,14,3,7,0,4,9,2] [] [] t205549 = true := by
  decide +kernel
def t205548 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205548_ok : checkTreeNode 12 85 15 [1,5,12,8,0,3,7,0,4,9,2] [14] [] t205548 = true := by
  decide +kernel
def t205547 : CertTree := (.conflictDup 5 7 8 11)
theorem t205547_ok : checkTreeNode 12 85 15 [1,5,0,9,7,3,14,8,4,11,2] [] [] t205547 = true := by
  decide +kernel
def t205546 : CertTree := (.conflictDup 2 4 7 10)
theorem t205546_ok : checkTreeNode 12 85 15 [1,5,14,9,7,3,0,8,4,11,2] [] [] t205546 = true := by
  decide +kernel
def t205545 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205545_ok : checkTreeNode 12 85 15 [1,5,0,9,7,3,0,8,4,11,2] [14] [] t205545 = true := by
  decide +kernel
def t195313 : CertTree := (.branch false t205548 [(4,t205549),(7,t205550)])
theorem t195313_ok : checkTreeNode 12 85 14 [1,5,12,8,0,3,7,0,4,9,2] [] [] t195313 = true := by
  dsimp only [t195313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205548_ok,t205549_ok,t205550_ok]
  decide +kernel
def t195312 : CertTree := (.branch false t205545 [(2,t205546),(6,t205547)])
theorem t195312_ok : checkTreeNode 12 85 14 [1,5,0,9,7,3,0,8,4,11,2] [] [] t195312 = true := by
  dsimp only [t195312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205545_ok,t205546_ok,t205547_ok]
  decide +kernel
def t174422 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t174422_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,12,10,4,7,2] [] [] t174422 = true := by
  decide +kernel
def t174421 : CertTree := (.conflictDup 3 6 7 11)
theorem t174421_ok : checkTreeNode 12 85 13 [1,5,0,8,12,3,0,10,4,7,2] [] [] t174421 = true := by
  decide +kernel
def t174420 : CertTree := (.dual 10001 [(1429,p 0x1120e61e3148),(1428,p 0x3c7398314a)] [])
theorem t174420_ok : checkTreeNode 12 85 13 [1,5,12,8,0,3,0,10,4,7,2] [] [] t174420 = true := by
  decide +kernel
def t174419 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t174419_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,0,10,4,7,2] [12] [] t174419 = true := by
  decide +kernel
def t174418 : CertTree := (.conflictDup 4 7 8 11)
theorem t174418_ok : checkTreeNode 12 85 13 [1,5,0,9,8,3,7,0,4,12,2] [] [] t174418 = true := by
  decide +kernel
def t174417 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t174417_ok : checkTreeNode 12 85 13 [1,5,0,9,8,3,7,12,4,0,2] [] [] t174417 = true := by
  decide +kernel
def t174416 : CertTree := (.conflictDup 0 3 4 7)
theorem t174416_ok : checkTreeNode 12 85 13 [1,5,12,9,8,3,7,0,4,0,2] [] [] t174416 = true := by
  decide +kernel
def t174415 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t174415_ok : checkTreeNode 12 85 13 [1,5,0,9,8,3,7,0,4,0,2] [12] [] t174415 = true := by
  decide +kernel
def t174414 : CertTree := (.conflictDup 1 3 9 11)
theorem t174414_ok : checkTreeNode 12 85 13 [1,5,9,0,8,3,7,0,4,12,2] [] [] t174414 = true := by
  decide +kernel
def t174413 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t174413_ok : checkTreeNode 12 85 13 [1,5,9,0,8,3,7,12,4,0,2] [] [] t174413 = true := by
  decide +kernel
def t174412 : CertTree := (.dual 10003 [(93,p 0x5cb524b9683894184a0a),(655,p 0x5cb524b968389418420a),(841,p 0x5cb5244a10),(93,p 0x2e5a92),(94,p 0x2e5292)] [])
theorem t174412_ok : checkTreeNode 12 85 13 [1,5,9,12,8,3,7,0,4,0,2] [] [] t174412 = true := by
  decide +kernel
def t174411 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t174411_ok : checkTreeNode 12 85 13 [1,5,9,0,8,3,7,0,4,0,2] [12] [] t174411 = true := by
  decide +kernel
def t174410 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t174410_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,7,12,4,9,2] [] [] t174410 = true := by
  decide +kernel
def t174409 : CertTree := (.conflictDup 4 6 8 11)
theorem t174409_ok : checkTreeNode 12 85 13 [1,5,0,8,12,3,7,0,4,9,2] [] [] t174409 = true := by
  decide +kernel
def t174408 : CertTree := (.advance 8 10 t195313)
theorem t174408_ok : checkTreeNode 12 85 13 [1,5,12,8,0,3,7,0,4,9,2] [] [] t174408 = true := by
  dsimp only [t174408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195313_ok]
  decide +kernel
def t174407 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174407_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,7,0,4,9,2] [12] [] t174407 = true := by
  decide +kernel
def t174406 : CertTree := (.advance 9 11 t195312)
theorem t174406_ok : checkTreeNode 12 85 13 [1,5,0,9,7,3,0,8,4,11,2] [] [] t174406 = true := by
  dsimp only [t174406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195312_ok]
  decide +kernel
def t174405 : CertTree := (.conflictDup 1 3 9 11)
theorem t174405_ok : checkTreeNode 12 85 13 [1,5,9,0,7,3,8,0,4,12,2] [] [] t174405 = true := by
  decide +kernel
def t174404 : CertTree := (.dual 10006 [(556,p 0x2e5a922d4816a38b51878e41862083102),(1111,p 0x5cb5242908)] [])
theorem t174404_ok : checkTreeNode 12 85 13 [1,5,9,0,7,3,8,12,4,0,2] [] [] t174404 = true := by
  decide +kernel
def t174403 : CertTree := (.dual 10003 [(93,p 0x5cb524b9683894184a0a),(655,p 0x5cb524b968389418420a),(841,p 0x5cb5244a10),(93,p 0x2e5a92),(94,p 0x2e5292)] [])
theorem t174403_ok : checkTreeNode 12 85 13 [1,5,9,12,7,3,8,0,4,0,2] [] [] t174403 = true := by
  decide +kernel
def t174402 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t174402_ok : checkTreeNode 12 85 13 [1,5,9,0,7,3,8,0,4,0,2] [12] [] t174402 = true := by
  decide +kernel
def t140549 : CertTree := (.branch false t174419 [(2,t174420),(4,t174421),(6,t174422)])
theorem t140549_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,0,10,4,7,2] [] [] t140549 = true := by
  dsimp only [t140549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174419_ok,t174420_ok,t174421_ok,t174422_ok]
  decide +kernel
def t140548 : CertTree := (.branch false t174415 [(2,t174416),(7,t174417),(9,t174418)])
theorem t140548_ok : checkTreeNode 12 85 12 [1,5,0,9,8,3,7,0,4,0,2] [] [] t140548 = true := by
  dsimp only [t140548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174415_ok,t174416_ok,t174417_ok,t174418_ok]
  decide +kernel
def t140547 : CertTree := (.branch false t174411 [(3,t174412),(7,t174413),(9,t174414)])
theorem t140547_ok : checkTreeNode 12 85 12 [1,5,9,0,8,3,7,0,4,0,2] [] [] t140547 = true := by
  dsimp only [t140547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174411_ok,t174412_ok,t174413_ok,t174414_ok]
  decide +kernel
def t140546 : CertTree := (.branch false t174407 [(2,t174408),(4,t174409),(7,t174410)])
theorem t140546_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,7,0,4,9,2] [] [] t140546 = true := by
  dsimp only [t140546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174407_ok,t174408_ok,t174409_ok,t174410_ok]
  decide +kernel
def t140545 : CertTree := (.conflictDup 3 5 8 11)
theorem t140545_ok : checkTreeNode 12 85 12 [1,5,0,8,9,3,7,0,4,11,2] [] [] t140545 = true := by
  decide +kernel
def t140544 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t140544_ok : checkTreeNode 12 85 12 [1,5,0,8,9,3,7,11,4,0,2] [] [] t140544 = true := by
  decide +kernel
def t140543 : CertTree := (.conflictDup 2 4 4 7)
theorem t140543_ok : checkTreeNode 12 85 12 [1,5,11,8,9,3,7,0,4,0,2] [] [] t140543 = true := by
  decide +kernel
def t140542 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t140542_ok : checkTreeNode 12 85 12 [1,5,0,8,9,3,7,0,4,0,2] [11] [] t140542 = true := by
  decide +kernel
def t140541 : CertTree := (.conflictDup 2 4 8 11)
theorem t140541_ok : checkTreeNode 12 85 12 [1,5,9,8,0,3,7,0,4,11,2] [] [] t140541 = true := by
  decide +kernel
def t140540 : CertTree := (.conflictDup 0 3 7 9)
theorem t140540_ok : checkTreeNode 12 85 12 [1,5,9,8,0,3,7,11,4,0,2] [] [] t140540 = true := by
  decide +kernel
def t140539 : CertTree := (.conflictDup 1 3 4 6)
theorem t140539_ok : checkTreeNode 12 85 12 [1,5,9,8,11,3,7,0,4,0,2] [] [] t140539 = true := by
  decide +kernel
def t140538 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t140538_ok : checkTreeNode 12 85 12 [1,5,9,8,0,3,7,0,4,0,2] [11] [] t140538 = true := by
  decide +kernel
def t140537 : CertTree := (.conflictDup 1 3 9 11)
theorem t140537_ok : checkTreeNode 12 85 12 [1,5,8,0,9,3,7,0,4,11,2] [] [] t140537 = true := by
  decide +kernel
def t140536 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t140536_ok : checkTreeNode 12 85 12 [1,5,8,0,9,3,7,11,4,0,2] [] [] t140536 = true := by
  decide +kernel
def t140535 : CertTree := (.conflictDup 2 4 4 7)
theorem t140535_ok : checkTreeNode 12 85 12 [1,5,8,11,9,3,7,0,4,0,2] [] [] t140535 = true := by
  decide +kernel
def t140534 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t140534_ok : checkTreeNode 12 85 12 [1,5,8,0,9,3,7,0,4,0,2] [11] [] t140534 = true := by
  decide +kernel
def t140533 : CertTree := (.conflictDup 1 3 9 11)
theorem t140533_ok : checkTreeNode 12 85 12 [1,5,8,9,0,3,7,0,4,11,2] [] [] t140533 = true := by
  decide +kernel
def t140532 : CertTree := (.conflictDup 1 4 6 9)
theorem t140532_ok : checkTreeNode 12 85 12 [1,5,8,9,0,3,7,11,4,0,2] [] [] t140532 = true := by
  decide +kernel
def t140531 : CertTree := (.conflictDup 0 3 4 6)
theorem t140531_ok : checkTreeNode 12 85 12 [1,5,8,9,11,3,7,0,4,0,2] [] [] t140531 = true := by
  decide +kernel
def t140530 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t140530_ok : checkTreeNode 12 85 12 [1,5,8,9,0,3,7,0,4,0,2] [11] [] t140530 = true := by
  decide +kernel
def t140529 : CertTree := (.advance 7 9 t174406)
theorem t140529_ok : checkTreeNode 12 85 12 [1,5,0,9,7,3,0,8,4,11,2] [] [] t140529 = true := by
  dsimp only [t140529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174406_ok]
  decide +kernel
def t140528 : CertTree := (.conflictDup 3 6 6 8)
theorem t140528_ok : checkTreeNode 12 85 12 [1,5,0,9,7,3,11,8,4,0,2] [] [] t140528 = true := by
  decide +kernel
def t140527 : CertTree := (.conflictDup 1 3 3 5)
theorem t140527_ok : checkTreeNode 12 85 12 [1,5,11,9,7,3,0,8,4,0,2] [] [] t140527 = true := by
  decide +kernel
def t140526 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140526_ok : checkTreeNode 12 85 12 [1,5,0,9,7,3,0,8,4,0,2] [11] [] t140526 = true := by
  decide +kernel
def t140525 : CertTree := (.conflictDup 0 3 8 10)
theorem t140525_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,0,8,4,11,2] [] [] t140525 = true := by
  decide +kernel
def t140524 : CertTree := (.conflictDup 1 3 5 7)
theorem t140524_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,11,8,4,0,2] [] [] t140524 = true := by
  decide +kernel
def t140523 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t140523_ok : checkTreeNode 12 85 12 [1,5,9,11,7,3,0,8,4,0,2] [] [] t140523 = true := by
  decide +kernel
def t140522 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140522_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,0,8,4,0,2] [11] [] t140522 = true := by
  decide +kernel
def t140521 : CertTree := (.branch false t174402 [(3,t174403),(7,t174404),(9,t174405)])
theorem t140521_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,8,0,4,0,2] [] [] t140521 = true := by
  dsimp only [t140521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174402_ok,t174403_ok,t174404_ok,t174405_ok]
  decide +kernel
def t140520 : CertTree := (.conflictDup 7 9 9 11)
theorem t140520_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,0,9,4,11,2] [] [] t140520 = true := by
  decide +kernel
def t140519 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t140519_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,11,9,4,0,2] [] [] t140519 = true := by
  decide +kernel
def t140518 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t140518_ok : checkTreeNode 12 85 12 [1,5,11,8,7,3,0,9,4,0,2] [] [] t140518 = true := by
  decide +kernel
def t140517 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140517_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,0,9,4,0,2] [11] [] t140517 = true := by
  decide +kernel
def t140516 : CertTree := (.conflictDup 3 5 8 10)
theorem t140516_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,9,0,4,11,2] [] [] t140516 = true := by
  decide +kernel
def t140515 : CertTree := (.conflictDup 3 5 7 9)
theorem t140515_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,9,11,4,0,2] [] [] t140515 = true := by
  decide +kernel
def t140514 : CertTree := (.conflictDup 2 4 4 7)
theorem t140514_ok : checkTreeNode 12 85 12 [1,5,11,8,7,3,9,0,4,0,2] [] [] t140514 = true := by
  decide +kernel
def t140513 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t140513_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,9,0,4,0,2] [11] [] t140513 = true := by
  decide +kernel
def t140512 : CertTree := (.conflictDup 1 3 9 11)
theorem t140512_ok : checkTreeNode 12 85 12 [1,5,8,0,7,3,9,0,4,11,2] [] [] t140512 = true := by
  decide +kernel
def t140511 : CertTree := (.dual 10006 [(556,p 0x2e5a922d4816a38b51878e41862083102),(1111,p 0x5cb5242908)] [])
theorem t140511_ok : checkTreeNode 12 85 12 [1,5,8,0,7,3,9,11,4,0,2] [] [] t140511 = true := by
  decide +kernel
def t140510 : CertTree := (.conflictDup 2 4 4 7)
theorem t140510_ok : checkTreeNode 12 85 12 [1,5,8,11,7,3,9,0,4,0,2] [] [] t140510 = true := by
  decide +kernel
def t140509 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t140509_ok : checkTreeNode 12 85 12 [1,5,8,0,7,3,9,0,4,0,2] [11] [] t140509 = true := by
  decide +kernel
def t140508 : CertTree := (.conflictDup 5 7 8 11)
theorem t140508_ok : checkTreeNode 12 85 12 [1,5,0,7,0,3,11,9,4,8,2] [] [] t140508 = true := by
  decide +kernel
def t140507 : CertTree := (.conflictDup 4 6 8 11)
theorem t140507_ok : checkTreeNode 12 85 12 [1,5,0,7,11,3,0,9,4,8,2] [] [] t140507 = true := by
  decide +kernel
def t140506 : CertTree := (.conflictDup 1 4 7 11)
theorem t140506_ok : checkTreeNode 12 85 12 [1,5,11,7,0,3,0,9,4,8,2] [] [] t140506 = true := by
  decide +kernel
def t140505 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140505_ok : checkTreeNode 12 85 12 [1,5,0,7,0,3,0,9,4,8,2] [11] [] t140505 = true := by
  decide +kernel
def t101684 : CertTree := (.advance 8 10 t140549)
theorem t101684_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,0,10,4,7,2] [] [] t101684 = true := by
  dsimp only [t101684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140549_ok]
  decide +kernel
def t101683 : CertTree := (.conflictDup 5 7 8 11)
theorem t101683_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,10,0,4,7,2] [] [] t101683 = true := by
  decide +kernel
def t101682 : CertTree := (.conflictDup 4 6 8 11)
theorem t101682_ok : checkTreeNode 12 85 11 [1,5,0,8,10,3,0,0,4,7,2] [] [] t101682 = true := by
  decide +kernel
def t101681 : CertTree := (.dual 10002 [(1429,p 0x5d11ce61a3148),(1428,p 0x113c7398314a),(1429,p 0x113c7398294a)] [])
theorem t101681_ok : checkTreeNode 12 85 11 [1,5,10,8,0,3,0,0,4,7,2] [] [] t101681 = true := by
  decide +kernel
def t101680 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t101680_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,0,0,4,7,2] [10] [] t101680 = true := by
  decide +kernel
def t101679 : CertTree := (.conflictDup 4 6 9 11)
theorem t101679_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,0,7,4,10,2] [] [] t101679 = true := by
  decide +kernel
def t101678 : CertTree := (.conflictDup 3 5 6 8)
theorem t101678_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,10,7,4,0,2] [] [] t101678 = true := by
  decide +kernel
def t101677 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t101677_ok : checkTreeNode 12 85 11 [1,5,10,8,9,3,0,7,4,0,2] [] [] t101677 = true := by
  decide +kernel
def t101676 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101676_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,0,7,4,0,2] [10] [] t101676 = true := by
  decide +kernel
def t101675 : CertTree := (.conflictDup 4 6 9 11)
theorem t101675_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,0,7,4,10,2] [] [] t101675 = true := by
  decide +kernel
def t101674 : CertTree := (.conflictDup 1 3 5 7)
theorem t101674_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,10,7,4,0,2] [] [] t101674 = true := by
  decide +kernel
def t101673 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t101673_ok : checkTreeNode 12 85 11 [1,5,8,10,9,3,0,7,4,0,2] [] [] t101673 = true := by
  decide +kernel
def t101672 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t101672_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,0,7,4,0,2] [10] [] t101672 = true := by
  decide +kernel
def t101671 : CertTree := (.advance 4 6 t140548)
theorem t101671_ok : checkTreeNode 12 85 11 [1,5,0,9,8,3,7,0,4,0,2] [] [] t101671 = true := by
  dsimp only [t101671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140548_ok]
  decide +kernel
def t101670 : CertTree := (.advance 4 6 t140547)
theorem t101670_ok : checkTreeNode 12 85 11 [1,5,9,0,8,3,7,0,4,0,2] [] [] t101670 = true := by
  dsimp only [t101670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140547_ok]
  decide +kernel
def t101669 : CertTree := (.advance 9 11 t140546)
theorem t101669_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,7,0,4,9,2] [] [] t101669 = true := by
  dsimp only [t101669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140546_ok]
  decide +kernel
def t101668 : CertTree := (.branch false t140542 [(2,t140543),(7,t140544),(9,t140545)])
theorem t101668_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,7,0,4,0,2] [] [] t101668 = true := by
  dsimp only [t101668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140542_ok,t140543_ok,t140544_ok,t140545_ok]
  decide +kernel
def t101667 : CertTree := (.branch false t140538 [(4,t140539),(7,t140540),(9,t140541)])
theorem t101667_ok : checkTreeNode 12 85 11 [1,5,9,8,0,3,7,0,4,0,2] [] [] t101667 = true := by
  dsimp only [t101667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140538_ok,t140539_ok,t140540_ok,t140541_ok]
  decide +kernel
def t101666 : CertTree := (.branch false t140534 [(3,t140535),(7,t140536),(9,t140537)])
theorem t101666_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,7,0,4,0,2] [] [] t101666 = true := by
  dsimp only [t101666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140534_ok,t140535_ok,t140536_ok,t140537_ok]
  decide +kernel
def t101665 : CertTree := (.branch false t140530 [(4,t140531),(7,t140532),(9,t140533)])
theorem t101665_ok : checkTreeNode 12 85 11 [1,5,8,9,0,3,7,0,4,0,2] [] [] t101665 = true := by
  dsimp only [t101665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140530_ok,t140531_ok,t140532_ok,t140533_ok]
  decide +kernel
def t101664 : CertTree := (.branch false t140526 [(2,t140527),(6,t140528),(9,t140529)])
theorem t101664_ok : checkTreeNode 12 85 11 [1,5,0,9,7,3,0,8,4,0,2] [] [] t101664 = true := by
  dsimp only [t101664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140526_ok,t140527_ok,t140528_ok,t140529_ok]
  decide +kernel
def t101663 : CertTree := (.branch false t140522 [(3,t140523),(6,t140524),(9,t140525)])
theorem t101663_ok : checkTreeNode 12 85 11 [1,5,9,0,7,3,0,8,4,0,2] [] [] t101663 = true := by
  dsimp only [t101663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140522_ok,t140523_ok,t140524_ok,t140525_ok]
  decide +kernel
def t101662 : CertTree := (.advance 5 7 t140521)
theorem t101662_ok : checkTreeNode 12 85 11 [1,5,9,0,7,3,8,0,4,0,2] [] [] t101662 = true := by
  dsimp only [t101662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140521_ok]
  decide +kernel
def t101661 : CertTree := (.branch false t140517 [(2,t140518),(6,t140519),(9,t140520)])
theorem t101661_ok : checkTreeNode 12 85 11 [1,5,0,8,7,3,0,9,4,0,2] [] [] t101661 = true := by
  dsimp only [t101661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140517_ok,t140518_ok,t140519_ok,t140520_ok]
  decide +kernel
def t101660 : CertTree := (.branch false t140513 [(2,t140514),(7,t140515),(9,t140516)])
theorem t101660_ok : checkTreeNode 12 85 11 [1,5,0,8,7,3,9,0,4,0,2] [] [] t101660 = true := by
  dsimp only [t101660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140513_ok,t140514_ok,t140515_ok,t140516_ok]
  decide +kernel
def t101659 : CertTree := (.branch false t140509 [(3,t140510),(7,t140511),(9,t140512)])
theorem t101659_ok : checkTreeNode 12 85 11 [1,5,8,0,7,3,9,0,4,0,2] [] [] t101659 = true := by
  dsimp only [t101659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140509_ok,t140510_ok,t140511_ok,t140512_ok]
  decide +kernel
def t101658 : CertTree := (.branch false t140505 [(2,t140506),(4,t140507),(6,t140508)])
theorem t101658_ok : checkTreeNode 12 85 11 [1,5,0,7,0,3,0,9,4,8,2] [] [] t101658 = true := by
  dsimp only [t101658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140505_ok,t140506_ok,t140507_ok,t140508_ok]
  decide +kernel
def t101657 : CertTree := (.conflictDup 5 7 8 10)
theorem t101657_ok : checkTreeNode 12 85 11 [1,5,0,7,0,3,10,8,4,9,2] [] [] t101657 = true := by
  decide +kernel
def t101656 : CertTree := (.conflictDup 4 6 8 10)
theorem t101656_ok : checkTreeNode 12 85 11 [1,5,0,7,10,3,0,8,4,9,2] [] [] t101656 = true := by
  decide +kernel
def t101655 : CertTree := (.conflictDup 1 3 8 11)
theorem t101655_ok : checkTreeNode 12 85 11 [1,5,10,7,0,3,0,8,4,9,2] [] [] t101655 = true := by
  decide +kernel
def t101654 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101654_ok : checkTreeNode 12 85 11 [1,5,0,7,0,3,0,8,4,9,2] [10] [] t101654 = true := by
  decide +kernel
def t101653 : CertTree := (.conflictDup 4 6 9 11)
theorem t101653_ok : checkTreeNode 12 85 11 [1,5,0,7,9,3,8,0,4,10,2] [] [] t101653 = true := by
  decide +kernel
def t101652 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t101652_ok : checkTreeNode 12 85 11 [1,5,0,7,9,3,8,10,4,0,2] [] [] t101652 = true := by
  decide +kernel
def t101651 : CertTree := (.conflictDup 0 3 3 5)
theorem t101651_ok : checkTreeNode 12 85 11 [1,5,10,7,9,3,8,0,4,0,2] [] [] t101651 = true := by
  decide +kernel
def t101650 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t101650_ok : checkTreeNode 12 85 11 [1,5,0,7,9,3,8,0,4,0,2] [10] [] t101650 = true := by
  decide +kernel
def t101649 : CertTree := (.conflictDup 2 4 8 11)
theorem t101649_ok : checkTreeNode 12 85 11 [1,5,9,7,0,3,8,0,4,10,2] [] [] t101649 = true := by
  decide +kernel
def t101648 : CertTree := (.conflictDup 1 3 7 9)
theorem t101648_ok : checkTreeNode 12 85 11 [1,5,9,7,0,3,8,10,4,0,2] [] [] t101648 = true := by
  decide +kernel
def t101647 : CertTree := (.conflictDup 1 4 4 7)
theorem t101647_ok : checkTreeNode 12 85 11 [1,5,9,7,10,3,8,0,4,0,2] [] [] t101647 = true := by
  decide +kernel
def t101646 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t101646_ok : checkTreeNode 12 85 11 [1,5,9,7,0,3,8,0,4,0,2] [10] [] t101646 = true := by
  decide +kernel
def t101645 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t101645_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,0,9,4,10,2] [] [] t101645 = true := by
  decide +kernel
def t101644 : CertTree := (.conflictDup 5 7 7 9)
theorem t101644_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,10,9,4,0,2] [] [] t101644 = true := by
  decide +kernel
def t101643 : CertTree := (.conflictDup 1 3 3 5)
theorem t101643_ok : checkTreeNode 12 85 11 [1,5,10,7,8,3,0,9,4,0,2] [] [] t101643 = true := by
  decide +kernel
def t101642 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101642_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,0,9,4,0,2] [10] [] t101642 = true := by
  decide +kernel
def t101641 : CertTree := (.conflictDup 5 7 9 11)
theorem t101641_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,9,0,4,10,2] [] [] t101641 = true := by
  decide +kernel
def t101640 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t101640_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,9,10,4,0,2] [] [] t101640 = true := by
  decide +kernel
def t101639 : CertTree := (.conflictDup 1 3 3 5)
theorem t101639_ok : checkTreeNode 12 85 11 [1,5,10,7,8,3,9,0,4,0,2] [] [] t101639 = true := by
  decide +kernel
def t101638 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t101638_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,9,0,4,0,2] [10] [] t101638 = true := by
  decide +kernel
def t63750 : CertTree := (.branch false t101680 [(2,t101681),(4,t101682),(6,t101683),(7,t101684)])
theorem t63750_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,0,4,7,2] [] [] t63750 = true := by
  dsimp only [t63750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101680_ok,t101681_ok,t101682_ok,t101683_ok,t101684_ok]
  decide +kernel
def t63749 : CertTree := (.conflictDup 7 9 9 11)
theorem t63749_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,7,4,9,2] [] [] t63749 = true := by
  decide +kernel
def t63748 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t63748_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,9,7,4,0,2] [] [] t63748 = true := by
  decide +kernel
def t63747 : CertTree := (.branch false t101676 [(2,t101677),(6,t101678),(9,t101679)])
theorem t63747_ok : checkTreeNode 12 85 10 [1,5,0,8,9,3,0,7,4,0,2] [] [] t63747 = true := by
  dsimp only [t63747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101676_ok,t101677_ok,t101678_ok,t101679_ok]
  decide +kernel
def t63746 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63746_ok : checkTreeNode 12 85 10 [1,5,9,8,0,3,0,7,4,0,2] [] [] t63746 = true := by
  decide +kernel
def t63745 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63745_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,7,4,0,2] [9] [] t63745 = true := by
  decide +kernel
def t63744 : CertTree := (.conflictDup 7 9 9 11)
theorem t63744_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,0,7,4,9,2] [] [] t63744 = true := by
  decide +kernel
def t63743 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t63743_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,9,7,4,0,2] [] [] t63743 = true := by
  decide +kernel
def t63742 : CertTree := (.branch false t101672 [(3,t101673),(6,t101674),(9,t101675)])
theorem t63742_ok : checkTreeNode 12 85 10 [1,5,8,0,9,3,0,7,4,0,2] [] [] t63742 = true := by
  dsimp only [t63742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101672_ok,t101673_ok,t101674_ok,t101675_ok]
  decide +kernel
def t63741 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63741_ok : checkTreeNode 12 85 10 [1,5,8,9,0,3,0,7,4,0,2] [] [] t63741 = true := by
  decide +kernel
def t63740 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t63740_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,0,7,4,0,2] [9] [] t63740 = true := by
  decide +kernel
def t63739 : CertTree := (.conflictDup 4 6 9 11)
theorem t63739_ok : checkTreeNode 12 85 10 [1,5,0,0,8,3,7,0,4,9,2] [] [] t63739 = true := by
  decide +kernel
def t63738 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t63738_ok : checkTreeNode 12 85 10 [1,5,0,0,8,3,7,9,4,0,2] [] [] t63738 = true := by
  decide +kernel
def t63737 : CertTree := (.advance 5 7 t101671)
theorem t63737_ok : checkTreeNode 12 85 10 [1,5,0,9,8,3,7,0,4,0,2] [] [] t63737 = true := by
  dsimp only [t63737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101671_ok]
  decide +kernel
def t63736 : CertTree := (.advance 5 7 t101670)
theorem t63736_ok : checkTreeNode 12 85 10 [1,5,9,0,8,3,7,0,4,0,2] [] [] t63736 = true := by
  dsimp only [t63736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101670_ok]
  decide +kernel
def t63735 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t63735_ok : checkTreeNode 12 85 10 [1,5,0,0,8,3,7,0,4,0,2] [9] [] t63735 = true := by
  decide +kernel
def t63734 : CertTree := (.advance 5 7 t101669)
theorem t63734_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,0,4,9,2] [] [] t63734 = true := by
  dsimp only [t63734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101669_ok]
  decide +kernel
def t63733 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t63733_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,9,4,0,2] [] [] t63733 = true := by
  decide +kernel
def t63732 : CertTree := (.advance 5 7 t101668)
theorem t63732_ok : checkTreeNode 12 85 10 [1,5,0,8,9,3,7,0,4,0,2] [] [] t63732 = true := by
  dsimp only [t63732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101668_ok]
  decide +kernel
def t63731 : CertTree := (.advance 5 7 t101667)
theorem t63731_ok : checkTreeNode 12 85 10 [1,5,9,8,0,3,7,0,4,0,2] [] [] t63731 = true := by
  dsimp only [t63731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101667_ok]
  decide +kernel
def t63730 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63730_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,0,4,0,2] [9] [] t63730 = true := by
  decide +kernel
def t63729 : CertTree := (.conflictDup 1 3 8 10)
theorem t63729_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,7,0,4,9,2] [] [] t63729 = true := by
  decide +kernel
def t63728 : CertTree := (.conflictDup 1 3 7 9)
theorem t63728_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,7,9,4,0,2] [] [] t63728 = true := by
  decide +kernel
def t63727 : CertTree := (.advance 5 7 t101666)
theorem t63727_ok : checkTreeNode 12 85 10 [1,5,8,0,9,3,7,0,4,0,2] [] [] t63727 = true := by
  dsimp only [t63727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101666_ok]
  decide +kernel
def t63726 : CertTree := (.advance 5 7 t101665)
theorem t63726_ok : checkTreeNode 12 85 10 [1,5,8,9,0,3,7,0,4,0,2] [] [] t63726 = true := by
  dsimp only [t63726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101665_ok]
  decide +kernel
def t63725 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t63725_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,7,0,4,0,2] [9] [] t63725 = true := by
  decide +kernel
def t63724 : CertTree := (.dual 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71218c6),(1,p 0x2108)] [])
theorem t63724_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,0,8,4,9,2] [] [] t63724 = true := by
  decide +kernel
def t63723 : CertTree := (.conflictDup 5 7 7 9)
theorem t63723_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,9,8,4,0,2] [] [] t63723 = true := by
  decide +kernel
def t63722 : CertTree := (.advance 4 6 t101664)
theorem t63722_ok : checkTreeNode 12 85 10 [1,5,0,9,7,3,0,8,4,0,2] [] [] t63722 = true := by
  dsimp only [t63722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101664_ok]
  decide +kernel
def t63721 : CertTree := (.advance 4 6 t101663)
theorem t63721_ok : checkTreeNode 12 85 10 [1,5,9,0,7,3,0,8,4,0,2] [] [] t63721 = true := by
  dsimp only [t63721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101663_ok]
  decide +kernel
def t63720 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t63720_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,0,8,4,0,2] [9] [] t63720 = true := by
  decide +kernel
def t63719 : CertTree := (.conflictDup 5 7 9 11)
theorem t63719_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,8,0,4,9,2] [] [] t63719 = true := by
  decide +kernel
def t63718 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t63718_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,8,9,4,0,2] [] [] t63718 = true := by
  decide +kernel
def t63717 : CertTree := (.dual 10000 [(476,p 0xb96a4972d0716830a4144a083c718838c2),(953,p 0x5cb5244a101c318818c2),(952,p 0x5294)] [])
theorem t63717_ok : checkTreeNode 12 85 10 [1,5,0,9,7,3,8,0,4,0,2] [] [] t63717 = true := by
  decide +kernel
def t63716 : CertTree := (.advance 4 6 t101662)
theorem t63716_ok : checkTreeNode 12 85 10 [1,5,9,0,7,3,8,0,4,0,2] [] [] t63716 = true := by
  dsimp only [t63716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101662_ok]
  decide +kernel
def t63715 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t63715_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,8,0,4,0,2] [9] [] t63715 = true := by
  decide +kernel
def t63714 : CertTree := (.conflictDup 3 5 8 11)
theorem t63714_ok : checkTreeNode 12 85 10 [1,5,0,8,7,3,0,0,4,9,2] [] [] t63714 = true := by
  decide +kernel
def t63713 : CertTree := (.advance 4 6 t101661)
theorem t63713_ok : checkTreeNode 12 85 10 [1,5,0,8,7,3,0,9,4,0,2] [] [] t63713 = true := by
  dsimp only [t63713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101661_ok]
  decide +kernel
def t63712 : CertTree := (.advance 4 6 t101660)
theorem t63712_ok : checkTreeNode 12 85 10 [1,5,0,8,7,3,9,0,4,0,2] [] [] t63712 = true := by
  dsimp only [t63712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101660_ok]
  decide +kernel
def t63711 : CertTree := (.conflictDup 0 3 3 5)
theorem t63711_ok : checkTreeNode 12 85 10 [1,5,9,8,7,3,0,0,4,0,2] [] [] t63711 = true := by
  decide +kernel
def t63710 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t63710_ok : checkTreeNode 12 85 10 [1,5,0,8,7,3,0,0,4,0,2] [9] [] t63710 = true := by
  decide +kernel
def t63709 : CertTree := (.conflictDup 1 3 8 10)
theorem t63709_ok : checkTreeNode 12 85 10 [1,5,8,0,7,3,0,0,4,9,2] [] [] t63709 = true := by
  decide +kernel
def t63708 : CertTree := (.conflictDup 1 3 7 9)
theorem t63708_ok : checkTreeNode 12 85 10 [1,5,8,0,7,3,0,9,4,0,2] [] [] t63708 = true := by
  decide +kernel
def t63707 : CertTree := (.advance 4 6 t101659)
theorem t63707_ok : checkTreeNode 12 85 10 [1,5,8,0,7,3,9,0,4,0,2] [] [] t63707 = true := by
  dsimp only [t63707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101659_ok]
  decide +kernel
def t63706 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t63706_ok : checkTreeNode 12 85 10 [1,5,8,9,7,3,0,0,4,0,2] [] [] t63706 = true := by
  decide +kernel
def t63705 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t63705_ok : checkTreeNode 12 85 10 [1,5,8,0,7,3,0,0,4,0,2] [9] [] t63705 = true := by
  decide +kernel
def t63704 : CertTree := (.advance 9 11 t101658)
theorem t63704_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,9,4,8,2] [] [] t63704 = true := by
  dsimp only [t63704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101658_ok]
  decide +kernel
def t63703 : CertTree := (.conflictDup 5 7 8 10)
theorem t63703_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,9,0,4,8,2] [] [] t63703 = true := by
  decide +kernel
def t63702 : CertTree := (.conflictDup 4 6 8 10)
theorem t63702_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,0,0,4,8,2] [] [] t63702 = true := by
  decide +kernel
def t63701 : CertTree := (.conflictDup 1 3 8 11)
theorem t63701_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,0,0,4,8,2] [] [] t63701 = true := by
  decide +kernel
def t63700 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t63700_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,0,4,8,2] [9] [] t63700 = true := by
  decide +kernel
def t63699 : CertTree := (.branch false t101654 [(2,t101655),(4,t101656),(6,t101657)])
theorem t63699_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,8,4,9,2] [] [] t63699 = true := by
  dsimp only [t63699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101654_ok,t101655_ok,t101656_ok,t101657_ok]
  decide +kernel
def t63698 : CertTree := (.conflictDup 5 7 7 9)
theorem t63698_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,9,8,4,0,2] [] [] t63698 = true := by
  decide +kernel
def t63697 : CertTree := (.conflictDup 4 6 7 9)
theorem t63697_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,0,8,4,0,2] [] [] t63697 = true := by
  decide +kernel
def t63696 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63696_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,0,8,4,0,2] [] [] t63696 = true := by
  decide +kernel
def t63695 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63695_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,8,4,0,2] [9] [] t63695 = true := by
  decide +kernel
def t63694 : CertTree := (.conflictDup 5 7 9 11)
theorem t63694_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,0,4,9,2] [] [] t63694 = true := by
  decide +kernel
def t63693 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t63693_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,9,4,0,2] [] [] t63693 = true := by
  decide +kernel
def t63692 : CertTree := (.branch false t101650 [(2,t101651),(7,t101652),(9,t101653)])
theorem t63692_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,8,0,4,0,2] [] [] t63692 = true := by
  dsimp only [t63692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101650_ok,t101651_ok,t101652_ok,t101653_ok]
  decide +kernel
def t63691 : CertTree := (.branch false t101646 [(4,t101647),(7,t101648),(9,t101649)])
theorem t63691_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,8,0,4,0,2] [] [] t63691 = true := by
  dsimp only [t63691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101646_ok,t101647_ok,t101648_ok,t101649_ok]
  decide +kernel
def t63690 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63690_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,0,4,0,2] [9] [] t63690 = true := by
  decide +kernel
def t63689 : CertTree := (.conflictDup 4 6 9 11)
theorem t63689_ok : checkTreeNode 12 85 10 [1,5,0,7,8,3,0,0,4,9,2] [] [] t63689 = true := by
  decide +kernel
def t63688 : CertTree := (.branch false t101642 [(2,t101643),(6,t101644),(9,t101645)])
theorem t63688_ok : checkTreeNode 12 85 10 [1,5,0,7,8,3,0,9,4,0,2] [] [] t63688 = true := by
  dsimp only [t63688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101642_ok,t101643_ok,t101644_ok,t101645_ok]
  decide +kernel
def t63687 : CertTree := (.branch false t101638 [(2,t101639),(7,t101640),(9,t101641)])
theorem t63687_ok : checkTreeNode 12 85 10 [1,5,0,7,8,3,9,0,4,0,2] [] [] t63687 = true := by
  dsimp only [t63687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101638_ok,t101639_ok,t101640_ok,t101641_ok]
  decide +kernel
def t63686 : CertTree := (.conflictDup 0 3 3 5)
theorem t63686_ok : checkTreeNode 12 85 10 [1,5,9,7,8,3,0,0,4,0,2] [] [] t63686 = true := by
  decide +kernel
def t63685 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t63685_ok : checkTreeNode 12 85 10 [1,5,0,7,8,3,0,0,4,0,2] [9] [] t63685 = true := by
  decide +kernel
def t63684 : CertTree := (.conflictDup 5 7 9 11)
theorem t63684_ok : checkTreeNode 12 85 10 [1,5,7,0,0,3,8,0,4,9,2] [] [] t63684 = true := by
  decide +kernel
def t63683 : CertTree := (.conflictDup 0 3 7 9)
theorem t63683_ok : checkTreeNode 12 85 10 [1,5,7,0,0,3,8,9,4,0,2] [] [] t63683 = true := by
  decide +kernel
def t63682 : CertTree := (.conflictDup 1 3 4 6)
theorem t63682_ok : checkTreeNode 12 85 10 [1,5,7,0,9,3,8,0,4,0,2] [] [] t63682 = true := by
  decide +kernel
def t63681 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t63681_ok : checkTreeNode 12 85 10 [1,5,7,9,0,3,8,0,4,0,2] [] [] t63681 = true := by
  decide +kernel
def t63680 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t63680_ok : checkTreeNode 12 85 10 [1,5,7,0,0,3,8,0,4,0,2] [9] [] t63680 = true := by
  decide +kernel
def t63679 : CertTree := (.conflictDup 4 6 9 11)
theorem t63679_ok : checkTreeNode 12 85 10 [1,5,7,0,8,3,0,0,4,9,2] [] [] t63679 = true := by
  decide +kernel
def t63678 : CertTree := (.conflictDup 0 3 7 9)
theorem t63678_ok : checkTreeNode 12 85 10 [1,5,7,0,8,3,0,9,4,0,2] [] [] t63678 = true := by
  decide +kernel
def t63677 : CertTree := (.conflictDup 1 3 5 7)
theorem t63677_ok : checkTreeNode 12 85 10 [1,5,7,0,8,3,9,0,4,0,2] [] [] t63677 = true := by
  decide +kernel
def t63676 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t63676_ok : checkTreeNode 12 85 10 [1,5,7,9,8,3,0,0,4,0,2] [] [] t63676 = true := by
  decide +kernel
def t63675 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t63675_ok : checkTreeNode 12 85 10 [1,5,7,0,8,3,0,0,4,0,2] [9] [] t63675 = true := by
  decide +kernel
def t34026 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t34026_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,8,4,7,2] [] [] t34026 = true := by
  decide +kernel
def t34025 : CertTree := (.conflictDup 5 7 8 10)
theorem t34025_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,8,0,4,7,2] [] [] t34025 = true := by
  decide +kernel
def t34024 : CertTree := (.conflictDup 4 6 8 10)
theorem t34024_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,0,0,4,7,2] [] [] t34024 = true := by
  decide +kernel
def t34023 : CertTree := (.advance 9 11 t63750)
theorem t34023_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,0,0,4,7,2] [] [] t34023 = true := by
  dsimp only [t34023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63750_ok]
  decide +kernel
def t34022 : CertTree := (.conflictDup 1 3 8 11)
theorem t34022_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,0,0,4,7,2] [] [] t34022 = true := by
  decide +kernel
def t34021 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t34021_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,0,4,7,2] [8] [] t34021 = true := by
  decide +kernel
def t34020 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t34020_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,7,4,8,2] [] [] t34020 = true := by
  decide +kernel
def t34019 : CertTree := (.conflictDup 5 7 7 9)
theorem t34019_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,8,7,4,0,2] [] [] t34019 = true := by
  decide +kernel
def t34018 : CertTree := (.conflictDup 4 6 7 9)
theorem t34018_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,0,7,4,0,2] [] [] t34018 = true := by
  decide +kernel
def t34017 : CertTree := (.branch false t63745 [(2,t63746),(4,t63747),(6,t63748),(9,t63749)])
theorem t34017_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,0,7,4,0,2] [] [] t34017 = true := by
  dsimp only [t34017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63745_ok,t63746_ok,t63747_ok,t63748_ok,t63749_ok]
  decide +kernel
def t34016 : CertTree := (.branch false t63740 [(3,t63741),(4,t63742),(6,t63743),(9,t63744)])
theorem t34016_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,0,7,4,0,2] [] [] t34016 = true := by
  dsimp only [t34016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63740_ok,t63741_ok,t63742_ok,t63743_ok,t63744_ok]
  decide +kernel
def t34015 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t34015_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,7,4,0,2] [8] [] t34015 = true := by
  decide +kernel
def t34014 : CertTree := (.conflictDup 5 7 9 11)
theorem t34014_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,0,4,8,2] [] [] t34014 = true := by
  decide +kernel
def t34013 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34013_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,8,4,0,2] [] [] t34013 = true := by
  decide +kernel
def t34012 : CertTree := (.branch false t63735 [(2,t63736),(3,t63737),(7,t63738),(9,t63739)])
theorem t34012_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,7,0,4,0,2] [] [] t34012 = true := by
  dsimp only [t34012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63735_ok,t63736_ok,t63737_ok,t63738_ok,t63739_ok]
  decide +kernel
def t34011 : CertTree := (.branch false t63730 [(2,t63731),(4,t63732),(7,t63733),(9,t63734)])
theorem t34011_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,7,0,4,0,2] [] [] t34011 = true := by
  dsimp only [t34011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63730_ok,t63731_ok,t63732_ok,t63733_ok,t63734_ok]
  decide +kernel
def t34010 : CertTree := (.branch false t63725 [(3,t63726),(4,t63727),(7,t63728),(9,t63729)])
theorem t34010_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,7,0,4,0,2] [] [] t34010 = true := by
  dsimp only [t34010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63725_ok,t63726_ok,t63727_ok,t63728_ok,t63729_ok]
  decide +kernel
def t34009 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t34009_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,0,4,0,2] [8] [] t34009 = true := by
  decide +kernel
def t34008 : CertTree := (.conflictDup 4 6 9 11)
theorem t34008_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,0,4,8,2] [] [] t34008 = true := by
  decide +kernel
def t34007 : CertTree := (.branch false t63720 [(2,t63721),(3,t63722),(6,t63723),(9,t63724)])
theorem t34007_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,8,4,0,2] [] [] t34007 = true := by
  dsimp only [t34007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63720_ok,t63721_ok,t63722_ok,t63723_ok,t63724_ok]
  decide +kernel
def t34006 : CertTree := (.branch false t63715 [(2,t63716),(3,t63717),(7,t63718),(9,t63719)])
theorem t34006_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,8,0,4,0,2] [] [] t34006 = true := by
  dsimp only [t34006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63715_ok,t63716_ok,t63717_ok,t63718_ok,t63719_ok]
  decide +kernel
def t34005 : CertTree := (.branch false t63710 [(2,t63711),(6,t63712),(7,t63713),(9,t63714)])
theorem t34005_ok : checkTreeNode 12 85 9 [1,5,0,8,7,3,0,0,4,0,2] [] [] t34005 = true := by
  dsimp only [t34005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63710_ok,t63711_ok,t63712_ok,t63713_ok,t63714_ok]
  decide +kernel
def t34004 : CertTree := (.branch false t63705 [(3,t63706),(6,t63707),(7,t63708),(9,t63709)])
theorem t34004_ok : checkTreeNode 12 85 9 [1,5,8,0,7,3,0,0,4,0,2] [] [] t34004 = true := by
  dsimp only [t34004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63705_ok,t63706_ok,t63707_ok,t63708_ok,t63709_ok]
  decide +kernel
def t34003 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t34003_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,0,4,0,2] [8] [] t34003 = true := by
  decide +kernel
def t34002 : CertTree := (.branch false t63700 [(2,t63701),(4,t63702),(6,t63703),(7,t63704)])
theorem t34002_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,0,4,8,2] [] [] t34002 = true := by
  dsimp only [t34002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63700_ok,t63701_ok,t63702_ok,t63703_ok,t63704_ok]
  decide +kernel
def t34001 : CertTree := (.branch false t63695 [(2,t63696),(4,t63697),(6,t63698),(9,t63699)])
theorem t34001_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,8,4,0,2] [] [] t34001 = true := by
  dsimp only [t34001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63695_ok,t63696_ok,t63697_ok,t63698_ok,t63699_ok]
  decide +kernel
def t34000 : CertTree := (.branch false t63690 [(2,t63691),(4,t63692),(7,t63693),(9,t63694)])
theorem t34000_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,8,0,4,0,2] [] [] t34000 = true := by
  dsimp only [t34000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63690_ok,t63691_ok,t63692_ok,t63693_ok,t63694_ok]
  decide +kernel
def t33999 : CertTree := (.branch false t63685 [(2,t63686),(6,t63687),(7,t63688),(9,t63689)])
theorem t33999_ok : checkTreeNode 12 85 9 [1,5,0,7,8,3,0,0,4,0,2] [] [] t33999 = true := by
  dsimp only [t33999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63685_ok,t63686_ok,t63687_ok,t63688_ok,t63689_ok]
  decide +kernel
def t33998 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t33998_ok : checkTreeNode 12 85 9 [1,5,8,7,0,3,0,0,4,0,2] [] [] t33998 = true := by
  decide +kernel
def t33997 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t33997_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,0,4,0,2] [8] [] t33997 = true := by
  decide +kernel
def t33996 : CertTree := (.conflictDup 1 3 8 10)
theorem t33996_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,0,4,8,2] [] [] t33996 = true := by
  decide +kernel
def t33995 : CertTree := (.conflictDup 1 3 7 9)
theorem t33995_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,8,4,0,2] [] [] t33995 = true := by
  decide +kernel
def t33994 : CertTree := (.branch false t63680 [(3,t63681),(4,t63682),(7,t63683),(9,t63684)])
theorem t33994_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,8,0,4,0,2] [] [] t33994 = true := by
  dsimp only [t33994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63680_ok,t63681_ok,t63682_ok,t63683_ok,t63684_ok]
  decide +kernel
def t33993 : CertTree := (.branch false t63675 [(3,t63676),(6,t63677),(7,t63678),(9,t63679)])
theorem t33993_ok : checkTreeNode 12 85 9 [1,5,7,0,8,3,0,0,4,0,2] [] [] t33993 = true := by
  dsimp only [t33993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63675_ok,t63676_ok,t63677_ok,t63678_ok,t63679_ok]
  decide +kernel
def t33992 : CertTree := (.dual 10000 [(476,p 0x172d492e992730f18a40c51852882942),(476,p 0x2e5a924d320e61e3148),(596,p 0x2e5a924d120e61a2948),(119,p 0x2e5a924cf1ce61a2948),(595,p 0xb96a4933c7398314a)] [])
theorem t33992_ok : checkTreeNode 12 85 9 [1,5,7,8,0,3,0,0,4,0,2] [] [] t33992 = true := by
  decide +kernel
def t33991 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t33991_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,0,4,0,2] [8] [] t33991 = true := by
  decide +kernel
def t17126 : CertTree := (.branch false t34021 [(2,t34022),(3,t34023),(4,t34024),(6,t34025),(7,t34026)])
theorem t17126_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,0,4,7,2] [] [] t17126 = true := by
  dsimp only [t17126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34021_ok,t34022_ok,t34023_ok,t34024_ok,t34025_ok,t34026_ok]
  decide +kernel
def t17125 : CertTree := (.branch false t34015 [(2,t34016),(3,t34017),(4,t34018),(6,t34019),(9,t34020)])
theorem t17125_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,7,4,0,2] [] [] t17125 = true := by
  dsimp only [t17125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34015_ok,t34016_ok,t34017_ok,t34018_ok,t34019_ok,t34020_ok]
  decide +kernel
def t17124 : CertTree := (.branch false t34009 [(2,t34010),(3,t34011),(4,t34012),(7,t34013),(9,t34014)])
theorem t17124_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,7,0,4,0,2] [] [] t17124 = true := by
  dsimp only [t17124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34009_ok,t34010_ok,t34011_ok,t34012_ok,t34013_ok,t34014_ok]
  decide +kernel
def t17123 : CertTree := (.branch false t34003 [(2,t34004),(3,t34005),(6,t34006),(7,t34007),(9,t34008)])
theorem t17123_ok : checkTreeNode 12 85 8 [1,5,0,0,7,3,0,0,4,0,2] [] [] t17123 = true := by
  dsimp only [t17123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34003_ok,t34004_ok,t34005_ok,t34006_ok,t34007_ok,t34008_ok]
  decide +kernel
def t17122 : CertTree := (.branch false t33997 [(2,t33998),(4,t33999),(6,t34000),(7,t34001),(9,t34002)])
theorem t17122_ok : checkTreeNode 12 85 8 [1,5,0,7,0,3,0,0,4,0,2] [] [] t17122 = true := by
  dsimp only [t17122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33997_ok,t33998_ok,t33999_ok,t34000_ok,t34001_ok,t34002_ok]
  decide +kernel
def t17121 : CertTree := (.branch false t33991 [(3,t33992),(4,t33993),(6,t33994),(7,t33995),(9,t33996)])
theorem t17121_ok : checkTreeNode 12 85 8 [1,5,7,0,0,3,0,0,4,0,2] [] [] t17121 = true := by
  dsimp only [t17121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33991_ok,t33992_ok,t33993_ok,t33994_ok,t33995_ok,t33996_ok]
  decide +kernel
def t17120 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t17120_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,0,4,0,2] [7] [] t17120 = true := by
  decide +kernel
def t7986 : CertTree := (.branch false t17120 [(2,t17121),(3,t17122),(4,t17123),(6,t17124),(7,t17125),(9,t17126)])
theorem t7986_ok : checkTreeNode 12 85 7 [1,5,0,0,0,3,0,0,4,0,2] [] [] t7986 = true := by
  dsimp only [t7986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17120_ok,t17121_ok,t17122_ok,t17123_ok,t17124_ok,t17125_ok,t17126_ok]
  decide +kernel
def t3052 : CertTree := (.advance 0 2 t7986)
theorem t3052_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,0,0,4,0,2] [] [] t3052 = true := by
  dsimp only [t3052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7986_ok]
  decide +kernel
end Pure12L85
