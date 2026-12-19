import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211164 : CertTree := (.conflictDup 3 6 7 11)
theorem t211164_ok : checkTreeNode 12 85 19 [1,3,8,18,7,6,10,9,5,15,2] [] [] t211164 = true := by
  decide +kernel
def t211163 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211163_ok : checkTreeNode 12 85 19 [1,3,8,0,7,6,10,9,5,15,2] [18] [] t211163 = true := by
  decide +kernel
def t211001 : CertTree := (.branch false t211163 [(3,t211164)])
theorem t211001_ok : checkTreeNode 12 85 18 [1,3,8,0,7,6,10,9,5,15,2] [] [] t211001 = true := by
  dsimp only [t211001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211163_ok,t211164_ok]
  decide +kernel
def t210485 : CertTree := (.advance 9 11 t211001)
theorem t210485_ok : checkTreeNode 12 85 17 [1,3,8,0,7,6,10,9,5,15,2] [] [] t210485 = true := by
  dsimp only [t210485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211001_ok]
  decide +kernel
def t209049 : CertTree := (.advance 5 7 t210485)
theorem t209049_ok : checkTreeNode 12 85 16 [1,3,8,0,7,6,10,9,5,15,2] [] [] t209049 = true := by
  dsimp only [t209049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210485_ok]
  decide +kernel
def t209048 : CertTree := (.conflictDup 2 5 5 9)
theorem t209048_ok : checkTreeNode 12 85 16 [1,3,8,15,7,6,10,9,5,0,2] [] [] t209048 = true := by
  decide +kernel
def t209047 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t209047_ok : checkTreeNode 12 85 16 [1,3,8,0,7,6,10,9,5,0,2] [15] [] t209047 = true := by
  decide +kernel
def t204536 : CertTree := (.branch false t209047 [(3,t209048),(9,t209049)])
theorem t204536_ok : checkTreeNode 12 85 15 [1,3,8,0,7,6,10,9,5,0,2] [] [] t204536 = true := by
  dsimp only [t204536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209047_ok,t209048_ok,t209049_ok]
  decide +kernel
def t204535 : CertTree := (.conflictDup 4 7 7 10)
theorem t204535_ok : checkTreeNode 12 85 15 [1,3,7,0,9,6,12,8,5,14,2] [] [] t204535 = true := by
  decide +kernel
def t204534 : CertTree := (.conflictDup 0 4 6 9)
theorem t204534_ok : checkTreeNode 12 85 15 [1,3,7,14,9,6,12,8,5,0,2] [] [] t204534 = true := by
  decide +kernel
def t204533 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204533_ok : checkTreeNode 12 85 15 [1,3,7,0,9,6,12,8,5,0,2] [14] [] t204533 = true := by
  decide +kernel
def t193488 : CertTree := (.conflictDup 3 5 6 8)
theorem t193488_ok : checkTreeNode 12 85 14 [1,3,0,8,13,6,11,10,5,7,2] [] [] t193488 = true := by
  decide +kernel
def t193487 : CertTree := (.conflictDup 1 4 7 11)
theorem t193487_ok : checkTreeNode 12 85 14 [1,3,13,8,0,6,11,10,5,7,2] [] [] t193487 = true := by
  decide +kernel
def t193486 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193486_ok : checkTreeNode 12 85 14 [1,3,0,8,0,6,11,10,5,7,2] [13] [] t193486 = true := by
  decide +kernel
def t193485 : CertTree := (.conflictDup 3 5 5 7)
theorem t193485_ok : checkTreeNode 12 85 14 [1,3,0,8,11,6,13,10,5,7,2] [] [] t193485 = true := by
  decide +kernel
def t193484 : CertTree := (.conflictDup 1 4 7 11)
theorem t193484_ok : checkTreeNode 12 85 14 [1,3,13,8,11,6,0,10,5,7,2] [] [] t193484 = true := by
  decide +kernel
def t193483 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193483_ok : checkTreeNode 12 85 14 [1,3,0,8,11,6,0,10,5,7,2] [13] [] t193483 = true := by
  decide +kernel
def t193482 : CertTree := (.conflictDup 4 7 7 11)
theorem t193482_ok : checkTreeNode 12 85 14 [1,3,0,8,11,6,10,13,5,7,2] [] [] t193482 = true := by
  decide +kernel
def t193481 : CertTree := (.conflictDup 1 3 5 7)
theorem t193481_ok : checkTreeNode 12 85 14 [1,3,13,8,11,6,10,0,5,7,2] [] [] t193481 = true := by
  decide +kernel
def t193480 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193480_ok : checkTreeNode 12 85 14 [1,3,0,8,11,6,10,0,5,7,2] [13] [] t193480 = true := by
  decide +kernel
def t193479 : CertTree := (.conflictDup 4 7 7 11)
theorem t193479_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,11,13,5,7,2] [] [] t193479 = true := by
  decide +kernel
def t193478 : CertTree := (.conflictDup 0 3 5 7)
theorem t193478_ok : checkTreeNode 12 85 14 [1,3,13,8,10,6,11,0,5,7,2] [] [] t193478 = true := by
  decide +kernel
def t193477 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193477_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,11,0,5,7,2] [13] [] t193477 = true := by
  decide +kernel
def t193476 : CertTree := (.advance 7 9 t204536)
theorem t193476_ok : checkTreeNode 12 85 14 [1,3,8,0,7,6,10,9,5,0,2] [] [] t193476 = true := by
  dsimp only [t193476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204536_ok]
  decide +kernel
def t193475 : CertTree := (.branch false t204533 [(3,t204534),(9,t204535)])
theorem t193475_ok : checkTreeNode 12 85 14 [1,3,7,0,9,6,12,8,5,0,2] [] [] t193475 = true := by
  dsimp only [t193475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204533_ok,t204534_ok,t204535_ok]
  decide +kernel
def t193474 : CertTree := (.conflictDup 4 6 9 11)
theorem t193474_ok : checkTreeNode 12 85 14 [1,3,7,0,9,6,8,12,5,13,2] [] [] t193474 = true := by
  decide +kernel
def t193473 : CertTree := (.conflictDup 2 4 6 8)
theorem t193473_ok : checkTreeNode 12 85 14 [1,3,7,13,9,6,8,12,5,0,2] [] [] t193473 = true := by
  decide +kernel
def t193472 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193472_ok : checkTreeNode 12 85 14 [1,3,7,0,9,6,8,12,5,0,2] [13] [] t193472 = true := by
  decide +kernel
def t193471 : CertTree := (.conflictDup 5 7 9 11)
theorem t193471_ok : checkTreeNode 12 85 14 [1,3,7,0,8,6,9,12,5,13,2] [] [] t193471 = true := by
  decide +kernel
def t193470 : CertTree := (.conflictDup 3 5 6 8)
theorem t193470_ok : checkTreeNode 12 85 14 [1,3,7,13,8,6,9,12,5,0,2] [] [] t193470 = true := by
  decide +kernel
def t193469 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193469_ok : checkTreeNode 12 85 14 [1,3,7,0,8,6,9,12,5,0,2] [13] [] t193469 = true := by
  decide +kernel
def t170579 : CertTree := (.branch false t193486 [(2,t193487),(4,t193488)])
theorem t170579_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,11,10,5,7,2] [] [] t170579 = true := by
  dsimp only [t170579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193486_ok,t193487_ok,t193488_ok]
  decide +kernel
def t170578 : CertTree := (.branch false t193483 [(2,t193484),(6,t193485)])
theorem t170578_ok : checkTreeNode 12 85 13 [1,3,0,8,11,6,0,10,5,7,2] [] [] t170578 = true := by
  dsimp only [t170578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193483_ok,t193484_ok,t193485_ok]
  decide +kernel
def t170577 : CertTree := (.branch false t193480 [(2,t193481),(7,t193482)])
theorem t170577_ok : checkTreeNode 12 85 13 [1,3,0,8,11,6,10,0,5,7,2] [] [] t170577 = true := by
  dsimp only [t170577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193480_ok,t193481_ok,t193482_ok]
  decide +kernel
def t170576 : CertTree := (.branch false t193477 [(2,t193478),(7,t193479)])
theorem t170576_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,11,0,5,7,2] [] [] t170576 = true := by
  dsimp only [t170576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193477_ok,t193478_ok,t193479_ok]
  decide +kernel
def t170575 : CertTree := (.advance 4 6 t193476)
theorem t170575_ok : checkTreeNode 12 85 13 [1,3,8,0,7,6,10,9,5,0,2] [] [] t170575 = true := by
  dsimp only [t170575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193476_ok]
  decide +kernel
def t170574 : CertTree := (.conflictDup 3 6 6 9)
theorem t170574_ok : checkTreeNode 12 85 13 [1,3,0,7,12,6,11,9,5,8,2] [] [] t170574 = true := by
  decide +kernel
def t170573 : CertTree := (.conflictDup 1 3 8 11)
theorem t170573_ok : checkTreeNode 12 85 13 [1,3,12,7,0,6,11,9,5,8,2] [] [] t170573 = true := by
  decide +kernel
def t170572 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170572_ok : checkTreeNode 12 85 13 [1,3,0,7,0,6,11,9,5,8,2] [12] [] t170572 = true := by
  decide +kernel
def t170571 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170571_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,0,8,5,12,2] [] [] t170571 = true := by
  decide +kernel
def t170570 : CertTree := (.advance 7 9 t193475)
theorem t170570_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,12,8,5,0,2] [] [] t170570 = true := by
  dsimp only [t170570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193475_ok]
  decide +kernel
def t170569 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t170569_ok : checkTreeNode 12 85 13 [1,3,7,12,9,6,0,8,5,0,2] [] [] t170569 = true := by
  decide +kernel
def t170568 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170568_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,0,8,5,0,2] [12] [] t170568 = true := by
  decide +kernel
def t170567 : CertTree := (.conflictDup 5 7 9 11)
theorem t170567_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,8,0,5,12,2] [] [] t170567 = true := by
  decide +kernel
def t170566 : CertTree := (.branch false t193472 [(3,t193473),(9,t193474)])
theorem t170566_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,8,12,5,0,2] [] [] t170566 = true := by
  dsimp only [t170566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193472_ok,t193473_ok,t193474_ok]
  decide +kernel
def t170565 : CertTree := (.conflictDup 0 4 4 7)
theorem t170565_ok : checkTreeNode 12 85 13 [1,3,7,12,9,6,8,0,5,0,2] [] [] t170565 = true := by
  decide +kernel
def t170564 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170564_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,8,0,5,0,2] [12] [] t170564 = true := by
  decide +kernel
def t170563 : CertTree := (.conflictDup 4 6 9 11)
theorem t170563_ok : checkTreeNode 12 85 13 [1,3,7,0,8,6,9,0,5,12,2] [] [] t170563 = true := by
  decide +kernel
def t170562 : CertTree := (.branch false t193469 [(3,t193470),(9,t193471)])
theorem t170562_ok : checkTreeNode 12 85 13 [1,3,7,0,8,6,9,12,5,0,2] [] [] t170562 = true := by
  dsimp only [t170562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193469_ok,t193470_ok,t193471_ok]
  decide +kernel
def t170561 : CertTree := (.conflictDup 0 4 4 7)
theorem t170561_ok : checkTreeNode 12 85 13 [1,3,7,12,8,6,9,0,5,0,2] [] [] t170561 = true := by
  decide +kernel
def t170560 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t170560_ok : checkTreeNode 12 85 13 [1,3,7,0,8,6,9,0,5,0,2] [12] [] t170560 = true := by
  decide +kernel
def t135544 : CertTree := (.advance 8 10 t170579)
theorem t135544_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,11,10,5,7,2] [] [] t135544 = true := by
  dsimp only [t135544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170579_ok]
  decide +kernel
def t135543 : CertTree := (.advance 8 10 t170578)
theorem t135543_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,0,10,5,7,2] [] [] t135543 = true := by
  dsimp only [t135543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170578_ok]
  decide +kernel
def t135542 : CertTree := (.conflictDup 1 3 8 11)
theorem t135542_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,0,10,5,7,2] [] [] t135542 = true := by
  decide +kernel
def t135541 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135541_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,0,10,5,7,2] [11] [] t135541 = true := by
  decide +kernel
def t135540 : CertTree := (.conflictDup 5 7 7 9)
theorem t135540_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,11,5,7,2] [] [] t135540 = true := by
  decide +kernel
def t135539 : CertTree := (.advance 8 10 t170577)
theorem t135539_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,10,0,5,7,2] [] [] t135539 = true := by
  dsimp only [t135539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170577_ok]
  decide +kernel
def t135538 : CertTree := (.conflictDup 1 3 8 11)
theorem t135538_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,10,0,5,7,2] [] [] t135538 = true := by
  decide +kernel
def t135537 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135537_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,0,5,7,2] [11] [] t135537 = true := by
  decide +kernel
def t135536 : CertTree := (.conflictDup 4 6 7 9)
theorem t135536_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,11,5,7,2] [] [] t135536 = true := by
  decide +kernel
def t135535 : CertTree := (.advance 8 10 t170576)
theorem t135535_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,11,0,5,7,2] [] [] t135535 = true := by
  dsimp only [t135535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170576_ok]
  decide +kernel
def t135534 : CertTree := (.conflictDup 1 3 8 11)
theorem t135534_ok : checkTreeNode 12 85 12 [1,3,11,8,10,6,0,0,5,7,2] [] [] t135534 = true := by
  decide +kernel
def t135533 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t135533_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,0,5,7,2] [11] [] t135533 = true := by
  decide +kernel
def t135532 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t135532_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,11,7,5,8,2] [] [] t135532 = true := by
  decide +kernel
def t135531 : CertTree := (.conflictDup 3 5 7 10)
theorem t135531_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,0,7,5,8,2] [] [] t135531 = true := by
  decide +kernel
def t135530 : CertTree := (.conflictDup 0 3 8 11)
theorem t135530_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,0,7,5,8,2] [] [] t135530 = true := by
  decide +kernel
def t135529 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135529_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,0,7,5,8,2] [11] [] t135529 = true := by
  decide +kernel
def t135528 : CertTree := (.conflictDup 3 5 7 9)
theorem t135528_ok : checkTreeNode 12 85 12 [1,3,0,9,7,6,8,11,5,10,2] [] [] t135528 = true := by
  decide +kernel
def t135527 : CertTree := (.conflictDup 0 3 8 10)
theorem t135527_ok : checkTreeNode 12 85 12 [1,3,11,9,7,6,8,0,5,10,2] [] [] t135527 = true := by
  decide +kernel
def t135526 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t135526_ok : checkTreeNode 12 85 12 [1,3,0,9,7,6,8,0,5,10,2] [11] [] t135526 = true := by
  decide +kernel
def t135525 : CertTree := (.conflictDup 4 6 9 11)
theorem t135525_ok : checkTreeNode 12 85 12 [1,3,0,8,7,6,10,9,5,11,2] [] [] t135525 = true := by
  decide +kernel
def t135524 : CertTree := (.conflictDup 1 3 7 9)
theorem t135524_ok : checkTreeNode 12 85 12 [1,3,11,8,7,6,10,9,5,0,2] [] [] t135524 = true := by
  decide +kernel
def t135523 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t135523_ok : checkTreeNode 12 85 12 [1,3,0,8,7,6,10,9,5,0,2] [11] [] t135523 = true := by
  decide +kernel
def t135522 : CertTree := (.advance 0 3 t170575)
theorem t135522_ok : checkTreeNode 12 85 12 [1,3,8,0,7,6,10,9,5,0,2] [] [] t135522 = true := by
  dsimp only [t135522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170575_ok]
  decide +kernel
def t135521 : CertTree := (.branch false t170572 [(2,t170573),(4,t170574)])
theorem t135521_ok : checkTreeNode 12 85 12 [1,3,0,7,0,6,11,9,5,8,2] [] [] t135521 = true := by
  dsimp only [t135521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170572_ok,t170573_ok,t170574_ok]
  decide +kernel
def t135520 : CertTree := (.conflictDup 3 6 7 11)
theorem t135520_ok : checkTreeNode 12 85 12 [1,3,0,7,11,6,0,9,5,8,2] [] [] t135520 = true := by
  decide +kernel
def t135519 : CertTree := (.conflictDup 0 3 8 11)
theorem t135519_ok : checkTreeNode 12 85 12 [1,3,11,7,0,6,0,9,5,8,2] [] [] t135519 = true := by
  decide +kernel
def t135518 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135518_ok : checkTreeNode 12 85 12 [1,3,0,7,0,6,0,9,5,8,2] [11] [] t135518 = true := by
  decide +kernel
def t135517 : CertTree := (.branch false t170568 [(3,t170569),(6,t170570),(9,t170571)])
theorem t135517_ok : checkTreeNode 12 85 12 [1,3,7,0,9,6,0,8,5,0,2] [] [] t135517 = true := by
  dsimp only [t135517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170568_ok,t170569_ok,t170570_ok,t170571_ok]
  decide +kernel
def t135516 : CertTree := (.branch false t170564 [(3,t170565),(7,t170566),(9,t170567)])
theorem t135516_ok : checkTreeNode 12 85 12 [1,3,7,0,9,6,8,0,5,0,2] [] [] t135516 = true := by
  dsimp only [t135516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170564_ok,t170565_ok,t170566_ok,t170567_ok]
  decide +kernel
def t135515 : CertTree := (.branch false t170560 [(3,t170561),(7,t170562),(9,t170563)])
theorem t135515_ok : checkTreeNode 12 85 12 [1,3,7,0,8,6,9,0,5,0,2] [] [] t135515 = true := by
  dsimp only [t135515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170560_ok,t170561_ok,t170562_ok,t170563_ok]
  decide +kernel
def t97359 : CertTree := (.branch false t135541 [(2,t135542),(4,t135543),(6,t135544)])
theorem t97359_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,10,5,7,2] [] [] t97359 = true := by
  dsimp only [t97359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135541_ok,t135542_ok,t135543_ok,t135544_ok]
  decide +kernel
def t97358 : CertTree := (.branch false t135537 [(2,t135538),(4,t135539),(7,t135540)])
theorem t97358_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,0,5,7,2] [] [] t97358 = true := by
  dsimp only [t97358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135537_ok,t135538_ok,t135539_ok,t135540_ok]
  decide +kernel
def t97357 : CertTree := (.branch false t135533 [(2,t135534),(6,t135535),(7,t135536)])
theorem t97357_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,0,5,7,2] [] [] t97357 = true := by
  dsimp only [t97357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135533_ok,t135534_ok,t135535_ok,t135536_ok]
  decide +kernel
def t97356 : CertTree := (.conflictDup 0 3 8 11)
theorem t97356_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,0,5,7,2] [] [] t97356 = true := by
  decide +kernel
def t97355 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t97355_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,0,5,7,2] [10] [] t97355 = true := by
  decide +kernel
def t97354 : CertTree := (.branch false t135529 [(2,t135530),(4,t135531),(6,t135532)])
theorem t97354_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,7,5,8,2] [] [] t97354 = true := by
  dsimp only [t97354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135529_ok,t135530_ok,t135531_ok,t135532_ok]
  decide +kernel
def t97353 : CertTree := (.conflictDup 7 9 9 11)
theorem t97353_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,7,5,10,2] [] [] t97353 = true := by
  decide +kernel
def t97352 : CertTree := (.conflictDup 3 5 6 8)
theorem t97352_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,10,7,5,0,2] [] [] t97352 = true := by
  decide +kernel
def t97351 : CertTree := (.conflictDup 0 3 4 6)
theorem t97351_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,0,7,5,0,2] [] [] t97351 = true := by
  decide +kernel
def t97350 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97350_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,7,5,0,2] [10] [] t97350 = true := by
  decide +kernel
def t97349 : CertTree := (.conflictDup 5 7 8 11)
theorem t97349_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,7,5,9,2] [] [] t97349 = true := by
  decide +kernel
def t97348 : CertTree := (.conflictDup 4 6 8 11)
theorem t97348_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,7,5,9,2] [] [] t97348 = true := by
  decide +kernel
def t97347 : CertTree := (.conflictDup 0 3 8 10)
theorem t97347_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,7,5,9,2] [] [] t97347 = true := by
  decide +kernel
def t97346 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97346_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,7,5,9,2] [10] [] t97346 = true := by
  decide +kernel
def t97345 : CertTree := (.conflictDup 7 9 9 11)
theorem t97345_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,7,5,10,2] [] [] t97345 = true := by
  decide +kernel
def t97344 : CertTree := (.conflictDup 3 5 6 8)
theorem t97344_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,10,7,5,0,2] [] [] t97344 = true := by
  decide +kernel
def t97343 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t97343_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,0,7,5,0,2] [] [] t97343 = true := by
  decide +kernel
def t97342 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97342_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,7,5,0,2] [10] [] t97342 = true := by
  decide +kernel
def t97341 : CertTree := (.conflictDup 3 5 8 11)
theorem t97341_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,0,5,10,2] [] [] t97341 = true := by
  decide +kernel
def t97340 : CertTree := (.conflictDup 3 5 6 8)
theorem t97340_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,10,5,0,2] [] [] t97340 = true := by
  decide +kernel
def t97339 : CertTree := (.conflictDup 1 3 5 7)
theorem t97339_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,7,0,5,0,2] [] [] t97339 = true := by
  decide +kernel
def t97338 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97338_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,0,5,0,2] [10] [] t97338 = true := by
  decide +kernel
def t97337 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t97337_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,7,10,5,9,2] [] [] t97337 = true := by
  decide +kernel
def t97336 : CertTree := (.conflictDup 4 6 8 11)
theorem t97336_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,7,0,5,9,2] [] [] t97336 = true := by
  decide +kernel
def t97335 : CertTree := (.conflictDup 0 3 8 10)
theorem t97335_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,7,0,5,9,2] [] [] t97335 = true := by
  decide +kernel
def t97334 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97334_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,7,0,5,9,2] [10] [] t97334 = true := by
  decide +kernel
def t97333 : CertTree := (.conflictDup 3 5 8 11)
theorem t97333_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,0,5,10,2] [] [] t97333 = true := by
  decide +kernel
def t97332 : CertTree := (.conflictDup 4 6 7 9)
theorem t97332_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,10,5,0,2] [] [] t97332 = true := by
  decide +kernel
def t97331 : CertTree := (.conflictDup 1 3 5 7)
theorem t97331_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,7,0,5,0,2] [] [] t97331 = true := by
  decide +kernel
def t97330 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97330_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,0,5,0,2] [10] [] t97330 = true := by
  decide +kernel
def t97329 : CertTree := (.conflictDup 0 3 9 11)
theorem t97329_ok : checkTreeNode 12 85 11 [1,3,8,0,9,6,7,0,5,10,2] [] [] t97329 = true := by
  decide +kernel
def t97328 : CertTree := (.conflictDup 4 6 7 9)
theorem t97328_ok : checkTreeNode 12 85 11 [1,3,8,0,9,6,7,10,5,0,2] [] [] t97328 = true := by
  decide +kernel
def t97327 : CertTree := (.conflictDup 0 4 4 7)
theorem t97327_ok : checkTreeNode 12 85 11 [1,3,8,10,9,6,7,0,5,0,2] [] [] t97327 = true := by
  decide +kernel
def t97326 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t97326_ok : checkTreeNode 12 85 11 [1,3,8,0,9,6,7,0,5,0,2] [10] [] t97326 = true := by
  decide +kernel
def t97325 : CertTree := (.branch false t135526 [(2,t135527),(7,t135528)])
theorem t97325_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,8,0,5,10,2] [] [] t97325 = true := by
  dsimp only [t97325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135526_ok,t135527_ok,t135528_ok]
  decide +kernel
def t97324 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c5a8c34518828c2)] [])
theorem t97324_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,8,10,5,0,2] [] [] t97324 = true := by
  decide +kernel
def t97323 : CertTree := (.conflictDup 0 3 5 7)
theorem t97323_ok : checkTreeNode 12 85 11 [1,3,10,9,7,6,8,0,5,0,2] [] [] t97323 = true := by
  decide +kernel
def t97322 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97322_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,8,0,5,0,2] [10] [] t97322 = true := by
  decide +kernel
def t97321 : CertTree := (.conflictDup 3 5 7 9)
theorem t97321_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,10,5,9,2] [] [] t97321 = true := by
  decide +kernel
def t97320 : CertTree := (.conflictDup 5 7 8 11)
theorem t97320_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,10,0,5,9,2] [] [] t97320 = true := by
  decide +kernel
def t97319 : CertTree := (.conflictDup 0 3 8 10)
theorem t97319_ok : checkTreeNode 12 85 11 [1,3,10,8,7,6,0,0,5,9,2] [] [] t97319 = true := by
  decide +kernel
def t97318 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t97318_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,0,5,9,2] [10] [] t97318 = true := by
  decide +kernel
def t97317 : CertTree := (.conflictDup 3 5 8 10)
theorem t97317_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,9,5,10,2] [] [] t97317 = true := by
  decide +kernel
def t97316 : CertTree := (.branch false t135523 [(2,t135524),(9,t135525)])
theorem t97316_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,10,9,5,0,2] [] [] t97316 = true := by
  dsimp only [t97316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135523_ok,t135524_ok,t135525_ok]
  decide +kernel
def t97315 : CertTree := (.conflictDup 0 3 7 9)
theorem t97315_ok : checkTreeNode 12 85 11 [1,3,10,8,7,6,0,9,5,0,2] [] [] t97315 = true := by
  decide +kernel
def t97314 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97314_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,9,5,0,2] [10] [] t97314 = true := by
  decide +kernel
def t97313 : CertTree := (.conflictDup 0 3 9 11)
theorem t97313_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,0,9,5,10,2] [] [] t97313 = true := by
  decide +kernel
def t97312 : CertTree := (.advance 1 3 t135522)
theorem t97312_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,10,9,5,0,2] [] [] t97312 = true := by
  dsimp only [t97312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135522_ok]
  decide +kernel
def t97311 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t97311_ok : checkTreeNode 12 85 11 [1,3,8,10,7,6,0,9,5,0,2] [] [] t97311 = true := by
  decide +kernel
def t97310 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t97310_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,0,9,5,0,2] [10] [] t97310 = true := by
  decide +kernel
def t97309 : CertTree := (.conflictDup 0 3 9 11)
theorem t97309_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,9,0,5,10,2] [] [] t97309 = true := by
  decide +kernel
def t97308 : CertTree := (.conflictDup 5 7 7 9)
theorem t97308_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,9,10,5,0,2] [] [] t97308 = true := by
  decide +kernel
def t97307 : CertTree := (.conflictDup 0 4 4 7)
theorem t97307_ok : checkTreeNode 12 85 11 [1,3,8,10,7,6,9,0,5,0,2] [] [] t97307 = true := by
  decide +kernel
def t97306 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t97306_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,9,0,5,0,2] [10] [] t97306 = true := by
  decide +kernel
def t97305 : CertTree := (.branch false t135518 [(2,t135519),(4,t135520),(6,t135521)])
theorem t97305_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,0,9,5,8,2] [] [] t97305 = true := by
  dsimp only [t97305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135518_ok,t135519_ok,t135520_ok,t135521_ok]
  decide +kernel
def t97304 : CertTree := (.conflictDup 5 7 8 11)
theorem t97304_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,10,8,5,9,2] [] [] t97304 = true := by
  decide +kernel
def t97303 : CertTree := (.conflictDup 4 6 8 11)
theorem t97303_ok : checkTreeNode 12 85 11 [1,3,0,7,10,6,0,8,5,9,2] [] [] t97303 = true := by
  decide +kernel
def t97302 : CertTree := (.conflictDup 0 3 8 10)
theorem t97302_ok : checkTreeNode 12 85 11 [1,3,10,7,0,6,0,8,5,9,2] [] [] t97302 = true := by
  decide +kernel
def t97301 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97301_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,0,8,5,9,2] [10] [] t97301 = true := by
  decide +kernel
def t97300 : CertTree := (.conflictDup 6 8 8 11)
theorem t97300_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,9,8,5,10,2] [] [] t97300 = true := by
  decide +kernel
def t97299 : CertTree := (.conflictDup 3 5 6 8)
theorem t97299_ok : checkTreeNode 12 85 11 [1,3,0,7,10,6,9,8,5,0,2] [] [] t97299 = true := by
  decide +kernel
def t97298 : CertTree := (.conflictDup 1 3 7 9)
theorem t97298_ok : checkTreeNode 12 85 11 [1,3,10,7,0,6,9,8,5,0,2] [] [] t97298 = true := by
  decide +kernel
def t97297 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t97297_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,9,8,5,0,2] [10] [] t97297 = true := by
  decide +kernel
def t97296 : CertTree := (.conflictDup 4 6 8 10)
theorem t97296_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,0,8,5,10,2] [] [] t97296 = true := by
  decide +kernel
def t97295 : CertTree := (.conflictDup 3 5 5 7)
theorem t97295_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,10,8,5,0,2] [] [] t97295 = true := by
  decide +kernel
def t97294 : CertTree := (.conflictDup 1 3 7 9)
theorem t97294_ok : checkTreeNode 12 85 11 [1,3,10,7,9,6,0,8,5,0,2] [] [] t97294 = true := by
  decide +kernel
def t97293 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t97293_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,0,8,5,0,2] [10] [] t97293 = true := by
  decide +kernel
def t97292 : CertTree := (.conflictDup 4 6 8 10)
theorem t97292_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,0,5,10,2] [] [] t97292 = true := by
  decide +kernel
def t97291 : CertTree := (.conflictDup 4 6 7 9)
theorem t97291_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,10,5,0,2] [] [] t97291 = true := by
  decide +kernel
def t97290 : CertTree := (.conflictDup 0 3 5 7)
theorem t97290_ok : checkTreeNode 12 85 11 [1,3,10,7,9,6,8,0,5,0,2] [] [] t97290 = true := by
  decide +kernel
def t97289 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t97289_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,0,5,0,2] [10] [] t97289 = true := by
  decide +kernel
def t97288 : CertTree := (.advance 0 3 t135517)
theorem t97288_ok : checkTreeNode 12 85 11 [1,3,7,0,9,6,0,8,5,0,2] [] [] t97288 = true := by
  dsimp only [t97288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135517_ok]
  decide +kernel
def t97287 : CertTree := (.advance 0 3 t135516)
theorem t97287_ok : checkTreeNode 12 85 11 [1,3,7,0,9,6,8,0,5,0,2] [] [] t97287 = true := by
  dsimp only [t97287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135516_ok]
  decide +kernel
def t97286 : CertTree := (.advance 0 3 t135515)
theorem t97286_ok : checkTreeNode 12 85 11 [1,3,7,0,8,6,9,0,5,0,2] [] [] t97286 = true := by
  dsimp only [t97286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135515_ok]
  decide +kernel
def t59751 : CertTree := (.branch false t97355 [(2,t97356),(4,t97357),(6,t97358),(7,t97359)])
theorem t59751_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,0,5,7,2] [] [] t59751 = true := by
  dsimp only [t59751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97355_ok,t97356_ok,t97357_ok,t97358_ok,t97359_ok]
  decide +kernel
def t59750 : CertTree := (.conflictDup 5 7 8 11)
theorem t59750_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,9,7,5,8,2] [] [] t59750 = true := by
  decide +kernel
def t59749 : CertTree := (.conflictDup 4 6 8 11)
theorem t59749_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,0,7,5,8,2] [] [] t59749 = true := by
  decide +kernel
def t59748 : CertTree := (.advance 9 11 t97354)
theorem t59748_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,0,7,5,8,2] [] [] t59748 = true := by
  dsimp only [t59748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97354_ok]
  decide +kernel
def t59747 : CertTree := (.conflictDup 0 3 8 10)
theorem t59747_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,0,7,5,8,2] [] [] t59747 = true := by
  decide +kernel
def t59746 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t59746_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,7,5,8,2] [9] [] t59746 = true := by
  decide +kernel
def t59745 : CertTree := (.conflictDup 4 6 8 10)
theorem t59745_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,7,5,9,2] [] [] t59745 = true := by
  decide +kernel
def t59744 : CertTree := (.dual 6 [(1,p 0x172d4916a40d24418820c2)] [])
theorem t59744_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,9,7,5,0,2] [] [] t59744 = true := by
  decide +kernel
def t59743 : CertTree := (.branch false t97350 [(2,t97351),(6,t97352),(9,t97353)])
theorem t59743_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,0,7,5,0,2] [] [] t59743 = true := by
  dsimp only [t59743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97350_ok,t97351_ok,t97352_ok,t97353_ok]
  decide +kernel
def t59742 : CertTree := (.conflictDup 1 3 7 9)
theorem t59742_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,0,7,5,0,2] [] [] t59742 = true := by
  decide +kernel
def t59741 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t59741_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,7,5,0,2] [9] [] t59741 = true := by
  decide +kernel
def t59740 : CertTree := (.branch false t97346 [(2,t97347),(4,t97348),(6,t97349)])
theorem t59740_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,7,5,9,2] [] [] t59740 = true := by
  dsimp only [t59740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97346_ok,t97347_ok,t97348_ok,t97349_ok]
  decide +kernel
def t59739 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59739_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,9,7,5,0,2] [] [] t59739 = true := by
  decide +kernel
def t59738 : CertTree := (.branch false t97342 [(2,t97343),(6,t97344),(9,t97345)])
theorem t59738_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,0,7,5,0,2] [] [] t59738 = true := by
  dsimp only [t59738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97342_ok,t97343_ok,t97344_ok,t97345_ok]
  decide +kernel
def t59737 : CertTree := (.conflictDup 1 3 7 9)
theorem t59737_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,0,7,5,0,2] [] [] t59737 = true := by
  decide +kernel
def t59736 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59736_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,7,5,0,2] [9] [] t59736 = true := by
  decide +kernel
def t59735 : CertTree := (.conflictDup 4 6 8 10)
theorem t59735_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,0,5,9,2] [] [] t59735 = true := by
  decide +kernel
def t59734 : CertTree := (.conflictDup 4 6 7 9)
theorem t59734_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,9,5,0,2] [] [] t59734 = true := by
  decide +kernel
def t59733 : CertTree := (.branch false t97338 [(2,t97339),(7,t97340),(9,t97341)])
theorem t59733_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,7,0,5,0,2] [] [] t59733 = true := by
  dsimp only [t59733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97338_ok,t97339_ok,t97340_ok,t97341_ok]
  decide +kernel
def t59732 : CertTree := (.conflictDup 0 3 5 7)
theorem t59732_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,7,0,5,0,2] [] [] t59732 = true := by
  decide +kernel
def t59731 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t59731_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,0,5,0,2] [9] [] t59731 = true := by
  decide +kernel
def t59730 : CertTree := (.branch false t97334 [(2,t97335),(4,t97336),(7,t97337)])
theorem t59730_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,0,5,9,2] [] [] t59730 = true := by
  dsimp only [t59730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97334_ok,t97335_ok,t97336_ok,t97337_ok]
  decide +kernel
def t59729 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t59729_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,9,5,0,2] [] [] t59729 = true := by
  decide +kernel
def t59728 : CertTree := (.branch false t97330 [(2,t97331),(7,t97332),(9,t97333)])
theorem t59728_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,7,0,5,0,2] [] [] t59728 = true := by
  dsimp only [t59728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97330_ok,t97331_ok,t97332_ok,t97333_ok]
  decide +kernel
def t59727 : CertTree := (.conflictDup 0 3 5 7)
theorem t59727_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,7,0,5,0,2] [] [] t59727 = true := by
  decide +kernel
def t59726 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t59726_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,0,5,0,2] [9] [] t59726 = true := by
  decide +kernel
def t59725 : CertTree := (.conflictDup 1 3 9 11)
theorem t59725_ok : checkTreeNode 12 85 10 [1,3,8,0,0,6,7,0,5,9,2] [] [] t59725 = true := by
  decide +kernel
def t59724 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t59724_ok : checkTreeNode 12 85 10 [1,3,8,0,0,6,7,9,5,0,2] [] [] t59724 = true := by
  decide +kernel
def t59723 : CertTree := (.branch false t97326 [(3,t97327),(7,t97328),(9,t97329)])
theorem t59723_ok : checkTreeNode 12 85 10 [1,3,8,0,9,6,7,0,5,0,2] [] [] t59723 = true := by
  dsimp only [t59723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97326_ok,t97327_ok,t97328_ok,t97329_ok]
  decide +kernel
def t59722 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t59722_ok : checkTreeNode 12 85 10 [1,3,8,9,0,6,7,0,5,0,2] [] [] t59722 = true := by
  decide +kernel
def t59721 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t59721_ok : checkTreeNode 12 85 10 [1,3,8,0,0,6,7,0,5,0,2] [9] [] t59721 = true := by
  decide +kernel
def t59720 : CertTree := (.conflictDup 5 7 8 10)
theorem t59720_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,8,0,5,9,2] [] [] t59720 = true := by
  decide +kernel
def t59719 : CertTree := (.conflictDup 5 7 7 9)
theorem t59719_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,8,9,5,0,2] [] [] t59719 = true := by
  decide +kernel
def t59718 : CertTree := (.branch false t97322 [(2,t97323),(7,t97324),(9,t97325)])
theorem t59718_ok : checkTreeNode 12 85 10 [1,3,0,9,7,6,8,0,5,0,2] [] [] t59718 = true := by
  dsimp only [t59718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97322_ok,t97323_ok,t97324_ok,t97325_ok]
  decide +kernel
def t59717 : CertTree := (.conflictDup 0 3 4 6)
theorem t59717_ok : checkTreeNode 12 85 10 [1,3,9,0,7,6,8,0,5,0,2] [] [] t59717 = true := by
  decide +kernel
def t59716 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t59716_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,8,0,5,0,2] [9] [] t59716 = true := by
  decide +kernel
def t59715 : CertTree := (.branch false t97318 [(2,t97319),(6,t97320),(7,t97321)])
theorem t59715_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,0,5,9,2] [] [] t59715 = true := by
  dsimp only [t59715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97318_ok,t97319_ok,t97320_ok,t97321_ok]
  decide +kernel
def t59714 : CertTree := (.branch false t97314 [(2,t97315),(6,t97316),(9,t97317)])
theorem t59714_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,9,5,0,2] [] [] t59714 = true := by
  dsimp only [t59714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97314_ok,t97315_ok,t97316_ok,t97317_ok]
  decide +kernel
def t59713 : CertTree := (.conflictDup 3 5 5 7)
theorem t59713_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,9,0,5,0,2] [] [] t59713 = true := by
  decide +kernel
def t59712 : CertTree := (.conflictDup 0 3 4 6)
theorem t59712_ok : checkTreeNode 12 85 10 [1,3,9,8,7,6,0,0,5,0,2] [] [] t59712 = true := by
  decide +kernel
def t59711 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t59711_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,0,5,0,2] [9] [] t59711 = true := by
  decide +kernel
def t59710 : CertTree := (.conflictDup 1 3 9 11)
theorem t59710_ok : checkTreeNode 12 85 10 [1,3,8,0,7,6,0,0,5,9,2] [] [] t59710 = true := by
  decide +kernel
def t59709 : CertTree := (.branch false t97310 [(3,t97311),(6,t97312),(9,t97313)])
theorem t59709_ok : checkTreeNode 12 85 10 [1,3,8,0,7,6,0,9,5,0,2] [] [] t59709 = true := by
  dsimp only [t59709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97310_ok,t97311_ok,t97312_ok,t97313_ok]
  decide +kernel
def t59708 : CertTree := (.branch false t97306 [(3,t97307),(7,t97308),(9,t97309)])
theorem t59708_ok : checkTreeNode 12 85 10 [1,3,8,0,7,6,9,0,5,0,2] [] [] t59708 = true := by
  dsimp only [t59708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97306_ok,t97307_ok,t97308_ok,t97309_ok]
  decide +kernel
def t59707 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t59707_ok : checkTreeNode 12 85 10 [1,3,8,9,7,6,0,0,5,0,2] [] [] t59707 = true := by
  decide +kernel
def t59706 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t59706_ok : checkTreeNode 12 85 10 [1,3,8,0,7,6,0,0,5,0,2] [9] [] t59706 = true := by
  decide +kernel
def t59705 : CertTree := (.advance 9 11 t97305)
theorem t59705_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,9,5,8,2] [] [] t59705 = true := by
  dsimp only [t59705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97305_ok]
  decide +kernel
def t59704 : CertTree := (.conflictDup 5 7 8 11)
theorem t59704_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,9,0,5,8,2] [] [] t59704 = true := by
  decide +kernel
def t59703 : CertTree := (.conflictDup 4 6 8 11)
theorem t59703_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,0,0,5,8,2] [] [] t59703 = true := by
  decide +kernel
def t59702 : CertTree := (.conflictDup 0 3 8 10)
theorem t59702_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,0,0,5,8,2] [] [] t59702 = true := by
  decide +kernel
def t59701 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t59701_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,0,5,8,2] [9] [] t59701 = true := by
  decide +kernel
def t59700 : CertTree := (.branch false t97301 [(2,t97302),(4,t97303),(6,t97304)])
theorem t59700_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,8,5,9,2] [] [] t59700 = true := by
  dsimp only [t59700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97301_ok,t97302_ok,t97303_ok,t97304_ok]
  decide +kernel
def t59699 : CertTree := (.branch false t97297 [(2,t97298),(4,t97299),(9,t97300)])
theorem t59699_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,9,8,5,0,2] [] [] t59699 = true := by
  dsimp only [t59699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97297_ok,t97298_ok,t97299_ok,t97300_ok]
  decide +kernel
def t59698 : CertTree := (.branch false t97293 [(2,t97294),(6,t97295),(9,t97296)])
theorem t59698_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,0,8,5,0,2] [] [] t59698 = true := by
  dsimp only [t59698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97293_ok,t97294_ok,t97295_ok,t97296_ok]
  decide +kernel
def t59697 : CertTree := (.conflictDup 0 3 7 9)
theorem t59697_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,0,8,5,0,2] [] [] t59697 = true := by
  decide +kernel
def t59696 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59696_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,8,5,0,2] [9] [] t59696 = true := by
  decide +kernel
def t59695 : CertTree := (.conflictDup 5 7 8 10)
theorem t59695_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,0,5,9,2] [] [] t59695 = true := by
  decide +kernel
def t59694 : CertTree := (.conflictDup 5 7 7 9)
theorem t59694_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,9,5,0,2] [] [] t59694 = true := by
  decide +kernel
def t59693 : CertTree := (.branch false t97289 [(2,t97290),(7,t97291),(9,t97292)])
theorem t59693_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,8,0,5,0,2] [] [] t59693 = true := by
  dsimp only [t59693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97289_ok,t97290_ok,t97291_ok,t97292_ok]
  decide +kernel
def t59692 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t59692_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,8,0,5,0,2] [] [] t59692 = true := by
  decide +kernel
def t59691 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t59691_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,0,5,0,2] [9] [] t59691 = true := by
  decide +kernel
def t59690 : CertTree := (.conflictDup 4 6 8 10)
theorem t59690_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,0,5,9,2] [] [] t59690 = true := by
  decide +kernel
def t59689 : CertTree := (.conflictDup 4 6 7 9)
theorem t59689_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,9,5,0,2] [] [] t59689 = true := by
  decide +kernel
def t59688 : CertTree := (.conflictDup 3 5 5 7)
theorem t59688_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,9,0,5,0,2] [] [] t59688 = true := by
  decide +kernel
def t59687 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t59687_ok : checkTreeNode 12 85 10 [1,3,9,7,8,6,0,0,5,0,2] [] [] t59687 = true := by
  decide +kernel
def t59686 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t59686_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,0,5,0,2] [9] [] t59686 = true := by
  decide +kernel
def t59685 : CertTree := (.conflictDup 0 3 9 11)
theorem t59685_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,0,8,5,9,2] [] [] t59685 = true := by
  decide +kernel
def t59684 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t59684_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,9,8,5,0,2] [] [] t59684 = true := by
  decide +kernel
def t59683 : CertTree := (.advance 1 3 t97288)
theorem t59683_ok : checkTreeNode 12 85 10 [1,3,7,0,9,6,0,8,5,0,2] [] [] t59683 = true := by
  dsimp only [t59683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97288_ok]
  decide +kernel
def t59682 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t59682_ok : checkTreeNode 12 85 10 [1,3,7,9,0,6,0,8,5,0,2] [] [] t59682 = true := by
  decide +kernel
def t59681 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t59681_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,0,8,5,0,2] [9] [] t59681 = true := by
  decide +kernel
def t59680 : CertTree := (.conflictDup 0 3 9 11)
theorem t59680_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,8,0,5,9,2] [] [] t59680 = true := by
  decide +kernel
def t59679 : CertTree := (.conflictDup 5 7 7 9)
theorem t59679_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,8,9,5,0,2] [] [] t59679 = true := by
  decide +kernel
def t59678 : CertTree := (.advance 1 3 t97287)
theorem t59678_ok : checkTreeNode 12 85 10 [1,3,7,0,9,6,8,0,5,0,2] [] [] t59678 = true := by
  dsimp only [t59678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97287_ok]
  decide +kernel
def t59677 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t59677_ok : checkTreeNode 12 85 10 [1,3,7,9,0,6,8,0,5,0,2] [] [] t59677 = true := by
  decide +kernel
def t59676 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t59676_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,8,0,5,0,2] [9] [] t59676 = true := by
  decide +kernel
def t59675 : CertTree := (.conflictDup 0 3 9 11)
theorem t59675_ok : checkTreeNode 12 85 10 [1,3,7,0,8,6,0,0,5,9,2] [] [] t59675 = true := by
  decide +kernel
def t59674 : CertTree := (.conflictDup 4 6 7 9)
theorem t59674_ok : checkTreeNode 12 85 10 [1,3,7,0,8,6,0,9,5,0,2] [] [] t59674 = true := by
  decide +kernel
def t59673 : CertTree := (.advance 1 3 t97286)
theorem t59673_ok : checkTreeNode 12 85 10 [1,3,7,0,8,6,9,0,5,0,2] [] [] t59673 = true := by
  dsimp only [t59673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97286_ok]
  decide +kernel
def t59672 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t59672_ok : checkTreeNode 12 85 10 [1,3,7,9,8,6,0,0,5,0,2] [] [] t59672 = true := by
  decide +kernel
def t59671 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t59671_ok : checkTreeNode 12 85 10 [1,3,7,0,8,6,0,0,5,0,2] [9] [] t59671 = true := by
  decide +kernel
def t31618 : CertTree := (.dual 10000 [(3333,p 0x2239cc34b1c318818c2),(3334,p 0x2108)] [])
theorem t31618_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,8,5,7,2] [] [] t31618 = true := by
  decide +kernel
def t31617 : CertTree := (.conflictDup 5 7 8 11)
theorem t31617_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,0,5,7,2] [] [] t31617 = true := by
  decide +kernel
def t31616 : CertTree := (.conflictDup 4 6 8 11)
theorem t31616_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,0,5,7,2] [] [] t31616 = true := by
  decide +kernel
def t31615 : CertTree := (.advance 9 11 t59751)
theorem t31615_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,0,5,7,2] [] [] t31615 = true := by
  dsimp only [t31615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59751_ok]
  decide +kernel
def t31614 : CertTree := (.conflictDup 0 3 8 10)
theorem t31614_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,0,5,7,2] [] [] t31614 = true := by
  decide +kernel
def t31613 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t31613_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,0,5,7,2] [8] [] t31613 = true := by
  decide +kernel
def t31612 : CertTree := (.branch false t59746 [(2,t59747),(3,t59748),(4,t59749),(6,t59750)])
theorem t31612_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,7,5,8,2] [] [] t31612 = true := by
  dsimp only [t31612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59746_ok,t59747_ok,t59748_ok,t59749_ok,t59750_ok]
  decide +kernel
def t31611 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31611_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,7,5,0,2] [] [] t31611 = true := by
  decide +kernel
def t31610 : CertTree := (.branch false t59741 [(2,t59742),(3,t59743),(6,t59744),(9,t59745)])
theorem t31610_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,7,5,0,2] [] [] t31610 = true := by
  dsimp only [t31610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59741_ok,t59742_ok,t59743_ok,t59744_ok,t59745_ok]
  decide +kernel
def t31609 : CertTree := (.branch false t59736 [(2,t59737),(4,t59738),(6,t59739),(9,t59740)])
theorem t31609_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,7,5,0,2] [] [] t31609 = true := by
  dsimp only [t31609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59736_ok,t59737_ok,t59738_ok,t59739_ok,t59740_ok]
  decide +kernel
def t31608 : CertTree := (.conflictDup 0 3 7 9)
theorem t31608_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,7,5,0,2] [] [] t31608 = true := by
  decide +kernel
def t31607 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t31607_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,7,5,0,2] [8] [] t31607 = true := by
  decide +kernel
def t31606 : CertTree := (.conflictDup 5 7 8 10)
theorem t31606_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,0,5,8,2] [] [] t31606 = true := by
  decide +kernel
def t31605 : CertTree := (.conflictDup 5 7 7 9)
theorem t31605_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,8,5,0,2] [] [] t31605 = true := by
  decide +kernel
def t31604 : CertTree := (.branch false t59731 [(2,t59732),(3,t59733),(7,t59734),(9,t59735)])
theorem t31604_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,7,0,5,0,2] [] [] t31604 = true := by
  dsimp only [t31604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59731_ok,t59732_ok,t59733_ok,t59734_ok,t59735_ok]
  decide +kernel
def t31603 : CertTree := (.branch false t59726 [(2,t59727),(4,t59728),(7,t59729),(9,t59730)])
theorem t31603_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,7,0,5,0,2] [] [] t31603 = true := by
  dsimp only [t31603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59726_ok,t59727_ok,t59728_ok,t59729_ok,t59730_ok]
  decide +kernel
def t31602 : CertTree := (.branch false t59721 [(3,t59722),(4,t59723),(7,t59724),(9,t59725)])
theorem t31602_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,7,0,5,0,2] [] [] t31602 = true := by
  dsimp only [t31602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59721_ok,t59722_ok,t59723_ok,t59724_ok,t59725_ok]
  decide +kernel
def t31601 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t31601_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,0,5,0,2] [8] [] t31601 = true := by
  decide +kernel
def t31600 : CertTree := (.conflictDup 4 6 8 10)
theorem t31600_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,0,5,8,2] [] [] t31600 = true := by
  decide +kernel
def t31599 : CertTree := (.conflictDup 4 6 7 9)
theorem t31599_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,8,5,0,2] [] [] t31599 = true := by
  decide +kernel
def t31598 : CertTree := (.branch false t59716 [(2,t59717),(3,t59718),(7,t59719),(9,t59720)])
theorem t31598_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,8,0,5,0,2] [] [] t31598 = true := by
  dsimp only [t31598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59716_ok,t59717_ok,t59718_ok,t59719_ok,t59720_ok]
  decide +kernel
def t31597 : CertTree := (.branch false t59711 [(2,t59712),(6,t59713),(7,t59714),(9,t59715)])
theorem t31597_ok : checkTreeNode 12 85 9 [1,3,0,8,7,6,0,0,5,0,2] [] [] t31597 = true := by
  dsimp only [t31597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59711_ok,t59712_ok,t59713_ok,t59714_ok,t59715_ok]
  decide +kernel
def t31596 : CertTree := (.branch false t59706 [(3,t59707),(6,t59708),(7,t59709),(9,t59710)])
theorem t31596_ok : checkTreeNode 12 85 9 [1,3,8,0,7,6,0,0,5,0,2] [] [] t31596 = true := by
  dsimp only [t31596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59706_ok,t59707_ok,t59708_ok,t59709_ok,t59710_ok]
  decide +kernel
def t31595 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t31595_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,0,5,0,2] [8] [] t31595 = true := by
  decide +kernel
def t31594 : CertTree := (.branch false t59701 [(2,t59702),(4,t59703),(6,t59704),(7,t59705)])
theorem t31594_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,0,5,8,2] [] [] t31594 = true := by
  dsimp only [t31594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59701_ok,t59702_ok,t59703_ok,t59704_ok,t59705_ok]
  decide +kernel
def t31593 : CertTree := (.branch false t59696 [(2,t59697),(4,t59698),(6,t59699),(9,t59700)])
theorem t31593_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,8,5,0,2] [] [] t31593 = true := by
  dsimp only [t31593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59696_ok,t59697_ok,t59698_ok,t59699_ok,t59700_ok]
  decide +kernel
def t31592 : CertTree := (.branch false t59691 [(2,t59692),(4,t59693),(7,t59694),(9,t59695)])
theorem t31592_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,8,0,5,0,2] [] [] t31592 = true := by
  dsimp only [t31592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59691_ok,t59692_ok,t59693_ok,t59694_ok,t59695_ok]
  decide +kernel
def t31591 : CertTree := (.branch false t59686 [(2,t59687),(6,t59688),(7,t59689),(9,t59690)])
theorem t31591_ok : checkTreeNode 12 85 9 [1,3,0,7,8,6,0,0,5,0,2] [] [] t31591 = true := by
  dsimp only [t31591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59686_ok,t59687_ok,t59688_ok,t59689_ok,t59690_ok]
  decide +kernel
def t31590 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31590_ok : checkTreeNode 12 85 9 [1,3,8,7,0,6,0,0,5,0,2] [] [] t31590 = true := by
  decide +kernel
def t31589 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t31589_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,0,5,0,2] [8] [] t31589 = true := by
  decide +kernel
def t31588 : CertTree := (.conflictDup 1 3 9 11)
theorem t31588_ok : checkTreeNode 12 85 9 [1,3,7,0,0,6,0,0,5,8,2] [] [] t31588 = true := by
  decide +kernel
def t31587 : CertTree := (.branch false t59681 [(3,t59682),(4,t59683),(6,t59684),(9,t59685)])
theorem t31587_ok : checkTreeNode 12 85 9 [1,3,7,0,0,6,0,8,5,0,2] [] [] t31587 = true := by
  dsimp only [t31587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59681_ok,t59682_ok,t59683_ok,t59684_ok,t59685_ok]
  decide +kernel
def t31586 : CertTree := (.branch false t59676 [(3,t59677),(4,t59678),(7,t59679),(9,t59680)])
theorem t31586_ok : checkTreeNode 12 85 9 [1,3,7,0,0,6,8,0,5,0,2] [] [] t31586 = true := by
  dsimp only [t31586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59676_ok,t59677_ok,t59678_ok,t59679_ok,t59680_ok]
  decide +kernel
def t31585 : CertTree := (.branch false t59671 [(3,t59672),(6,t59673),(7,t59674),(9,t59675)])
theorem t31585_ok : checkTreeNode 12 85 9 [1,3,7,0,8,6,0,0,5,0,2] [] [] t31585 = true := by
  dsimp only [t31585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59671_ok,t59672_ok,t59673_ok,t59674_ok,t59675_ok]
  decide +kernel
def t31584 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31584_ok : checkTreeNode 12 85 9 [1,3,7,8,0,6,0,0,5,0,2] [] [] t31584 = true := by
  decide +kernel
def t31583 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t31583_ok : checkTreeNode 12 85 9 [1,3,7,0,0,6,0,0,5,0,2] [8] [] t31583 = true := by
  decide +kernel
def t15700 : CertTree := (.branch false t31613 [(2,t31614),(3,t31615),(4,t31616),(6,t31617),(7,t31618)])
theorem t15700_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,0,5,7,2] [] [] t15700 = true := by
  dsimp only [t15700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31613_ok,t31614_ok,t31615_ok,t31616_ok,t31617_ok,t31618_ok]
  decide +kernel
def t15699 : CertTree := (.branch false t31607 [(2,t31608),(3,t31609),(4,t31610),(6,t31611),(9,t31612)])
theorem t15699_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,7,5,0,2] [] [] t15699 = true := by
  dsimp only [t15699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31607_ok,t31608_ok,t31609_ok,t31610_ok,t31611_ok,t31612_ok]
  decide +kernel
def t15698 : CertTree := (.branch false t31601 [(2,t31602),(3,t31603),(4,t31604),(7,t31605),(9,t31606)])
theorem t15698_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,7,0,5,0,2] [] [] t15698 = true := by
  dsimp only [t15698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31601_ok,t31602_ok,t31603_ok,t31604_ok,t31605_ok,t31606_ok]
  decide +kernel
def t15697 : CertTree := (.branch false t31595 [(2,t31596),(3,t31597),(6,t31598),(7,t31599),(9,t31600)])
theorem t15697_ok : checkTreeNode 12 85 8 [1,3,0,0,7,6,0,0,5,0,2] [] [] t15697 = true := by
  dsimp only [t15697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31595_ok,t31596_ok,t31597_ok,t31598_ok,t31599_ok,t31600_ok]
  decide +kernel
def t15696 : CertTree := (.branch false t31589 [(2,t31590),(4,t31591),(6,t31592),(7,t31593),(9,t31594)])
theorem t15696_ok : checkTreeNode 12 85 8 [1,3,0,7,0,6,0,0,5,0,2] [] [] t15696 = true := by
  dsimp only [t15696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31589_ok,t31590_ok,t31591_ok,t31592_ok,t31593_ok,t31594_ok]
  decide +kernel
def t15695 : CertTree := (.branch false t31583 [(3,t31584),(4,t31585),(6,t31586),(7,t31587),(9,t31588)])
theorem t15695_ok : checkTreeNode 12 85 8 [1,3,7,0,0,6,0,0,5,0,2] [] [] t15695 = true := by
  dsimp only [t15695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31583_ok,t31584_ok,t31585_ok,t31586_ok,t31587_ok,t31588_ok]
  decide +kernel
def t15694 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t15694_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,0,5,0,2] [7] [] t15694 = true := by
  decide +kernel
def t7245 : CertTree := (.branch false t15694 [(2,t15695),(3,t15696),(4,t15697),(6,t15698),(7,t15699),(9,t15700)])
theorem t7245_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,0,0,5,0,2] [] [] t7245 = true := by
  dsimp only [t7245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15694_ok,t15695_ok,t15696_ok,t15697_ok,t15698_ok,t15699_ok,t15700_ok]
  decide +kernel
end Pure12L85
