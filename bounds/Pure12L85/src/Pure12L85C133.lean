import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208110 : CertTree := (.conflictDup 6 8 8 10)
theorem t208110_ok : checkTreeNode 12 85 15 [2,5,8,0,10,1,14,4,12,6,3] [] [] t208110 = true := by
  decide +kernel
def t208109 : CertTree := (.conflictDup 3 6 7 11)
theorem t208109_ok : checkTreeNode 12 85 15 [2,5,8,14,10,1,0,4,12,6,3] [] [] t208109 = true := by
  decide +kernel
def t208108 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208108_ok : checkTreeNode 12 85 15 [2,5,8,0,10,1,0,4,12,6,3] [14] [] t208108 = true := by
  decide +kernel
def t201564 : CertTree := (.conflictDup 0 3 8 10)
theorem t201564_ok : checkTreeNode 12 85 14 [2,5,12,8,0,1,10,4,13,6,3] [] [] t201564 = true := by
  decide +kernel
def t201563 : CertTree := (.conflictDup 4 6 6 8)
theorem t201563_ok : checkTreeNode 12 85 14 [2,5,12,8,13,1,10,4,0,6,3] [] [] t201563 = true := by
  decide +kernel
def t201562 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t201562_ok : checkTreeNode 12 85 14 [2,5,12,8,0,1,10,4,0,6,3] [13] [] t201562 = true := by
  decide +kernel
def t201561 : CertTree := (.branch false t208108 [(3,t208109),(6,t208110)])
theorem t201561_ok : checkTreeNode 12 85 14 [2,5,8,0,10,1,0,4,12,6,3] [] [] t201561 = true := by
  dsimp only [t201561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208108_ok,t208109_ok,t208110_ok]
  decide +kernel
def t186414 : CertTree := (.dual 4 [(1,p 0x1120e61a2106)] [])
theorem t186414_ok : checkTreeNode 12 85 13 [2,7,6,0,10,1,0,4,12,5,3] [] [] t186414 = true := by
  decide +kernel
def t186413 : CertTree := (.conflictDup 1 3 5 7)
theorem t186413_ok : checkTreeNode 12 85 13 [2,7,6,0,10,1,12,4,0,5,3] [] [] t186413 = true := by
  decide +kernel
def t186412 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t186412_ok : checkTreeNode 12 85 13 [2,7,6,12,10,1,0,4,0,5,3] [] [] t186412 = true := by
  decide +kernel
def t186411 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186411_ok : checkTreeNode 12 85 13 [2,7,6,0,10,1,0,4,0,5,3] [12] [] t186411 = true := by
  decide +kernel
def t186410 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186410_ok : checkTreeNode 12 85 13 [2,5,0,8,0,1,10,4,12,6,3] [] [] t186410 = true := by
  decide +kernel
def t186409 : CertTree := (.dual 10005 [(667,p 0x172d2816938b4985a4a3c618830c2),(1333,p 0x18c6)] [])
theorem t186409_ok : checkTreeNode 12 85 13 [2,5,0,8,12,1,10,4,0,6,3] [] [] t186409 = true := by
  decide +kernel
def t186408 : CertTree := (.branch false t201562 [(4,t201563),(8,t201564)])
theorem t186408_ok : checkTreeNode 12 85 13 [2,5,12,8,0,1,10,4,0,6,3] [] [] t186408 = true := by
  dsimp only [t186408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201562_ok,t201563_ok,t201564_ok]
  decide +kernel
def t186407 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186407_ok : checkTreeNode 12 85 13 [2,5,0,8,0,1,10,4,0,6,3] [12] [] t186407 = true := by
  decide +kernel
def t186406 : CertTree := (.conflictDup 3 5 8 10)
theorem t186406_ok : checkTreeNode 12 85 13 [2,5,0,8,10,1,0,4,12,6,3] [] [] t186406 = true := by
  decide +kernel
def t186405 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186405_ok : checkTreeNode 12 85 13 [2,5,0,8,10,1,12,4,0,6,3] [] [] t186405 = true := by
  decide +kernel
def t186404 : CertTree := (.conflictDup 0 3 3 6)
theorem t186404_ok : checkTreeNode 12 85 13 [2,5,12,8,10,1,0,4,0,6,3] [] [] t186404 = true := by
  decide +kernel
def t186403 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186403_ok : checkTreeNode 12 85 13 [2,5,0,8,10,1,0,4,0,6,3] [12] [] t186403 = true := by
  decide +kernel
def t186402 : CertTree := (.advance 1 3 t201561)
theorem t186402_ok : checkTreeNode 12 85 13 [2,5,8,0,10,1,0,4,12,6,3] [] [] t186402 = true := by
  dsimp only [t186402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201561_ok]
  decide +kernel
def t186401 : CertTree := (.conflictDup 1 3 5 7)
theorem t186401_ok : checkTreeNode 12 85 13 [2,5,8,0,10,1,12,4,0,6,3] [] [] t186401 = true := by
  decide +kernel
def t186400 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t186400_ok : checkTreeNode 12 85 13 [2,5,8,12,10,1,0,4,0,6,3] [] [] t186400 = true := by
  decide +kernel
def t186399 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186399_ok : checkTreeNode 12 85 13 [2,5,8,0,10,1,0,4,0,6,3] [12] [] t186399 = true := by
  decide +kernel
def t157557 : CertTree := (.conflictDup 0 3 8 11)
theorem t157557_ok : checkTreeNode 12 85 12 [2,7,10,6,0,1,0,4,11,5,3] [] [] t157557 = true := by
  decide +kernel
def t157556 : CertTree := (.conflictDup 2 4 5 8)
theorem t157556_ok : checkTreeNode 12 85 12 [2,7,10,6,0,1,11,4,0,5,3] [] [] t157556 = true := by
  decide +kernel
def t157555 : CertTree := (.conflictDup 1 3 3 5)
theorem t157555_ok : checkTreeNode 12 85 12 [2,7,10,6,11,1,0,4,0,5,3] [] [] t157555 = true := by
  decide +kernel
def t157554 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157554_ok : checkTreeNode 12 85 12 [2,7,10,6,0,1,0,4,0,5,3] [11] [] t157554 = true := by
  decide +kernel
def t157553 : CertTree := (.branch false t186411 [(3,t186412),(6,t186413),(8,t186414)])
theorem t157553_ok : checkTreeNode 12 85 12 [2,7,6,0,10,1,0,4,0,5,3] [] [] t157553 = true := by
  dsimp only [t157553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186411_ok,t186412_ok,t186413_ok,t186414_ok]
  decide +kernel
def t157552 : CertTree := (.conflictDup 2 4 8 10)
theorem t157552_ok : checkTreeNode 12 85 12 [2,7,6,10,0,1,0,4,11,5,3] [] [] t157552 = true := by
  decide +kernel
def t157551 : CertTree := (.conflictDup 0 3 6 8)
theorem t157551_ok : checkTreeNode 12 85 12 [2,7,6,10,0,1,11,4,0,5,3] [] [] t157551 = true := by
  decide +kernel
def t157550 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t157550_ok : checkTreeNode 12 85 12 [2,7,6,10,11,1,0,4,0,5,3] [] [] t157550 = true := by
  decide +kernel
def t157549 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157549_ok : checkTreeNode 12 85 12 [2,7,6,10,0,1,0,4,0,5,3] [11] [] t157549 = true := by
  decide +kernel
def t157548 : CertTree := (.branch false t186407 [(2,t186408),(4,t186409),(8,t186410)])
theorem t157548_ok : checkTreeNode 12 85 12 [2,5,0,8,0,1,10,4,0,6,3] [] [] t157548 = true := by
  dsimp only [t157548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186407_ok,t186408_ok,t186409_ok,t186410_ok]
  decide +kernel
def t157547 : CertTree := (.branch false t186403 [(2,t186404),(6,t186405),(8,t186406)])
theorem t157547_ok : checkTreeNode 12 85 12 [2,5,0,8,10,1,0,4,0,6,3] [] [] t157547 = true := by
  dsimp only [t157547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186403_ok,t186404_ok,t186405_ok,t186406_ok]
  decide +kernel
def t157546 : CertTree := (.conflictDup 0 3 8 10)
theorem t157546_ok : checkTreeNode 12 85 12 [2,5,10,8,0,1,0,4,11,6,3] [] [] t157546 = true := by
  decide +kernel
def t157545 : CertTree := (.conflictDup 1 3 6 8)
theorem t157545_ok : checkTreeNode 12 85 12 [2,5,10,8,0,1,11,4,0,6,3] [] [] t157545 = true := by
  decide +kernel
def t157544 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t157544_ok : checkTreeNode 12 85 12 [2,5,10,8,11,1,0,4,0,6,3] [] [] t157544 = true := by
  decide +kernel
def t157543 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157543_ok : checkTreeNode 12 85 12 [2,5,10,8,0,1,0,4,0,6,3] [11] [] t157543 = true := by
  decide +kernel
def t157542 : CertTree := (.branch false t186399 [(3,t186400),(6,t186401),(8,t186402)])
theorem t157542_ok : checkTreeNode 12 85 12 [2,5,8,0,10,1,0,4,0,6,3] [] [] t157542 = true := by
  dsimp only [t157542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186399_ok,t186400_ok,t186401_ok,t186402_ok]
  decide +kernel
def t157541 : CertTree := (.conflictDup 0 3 7 9)
theorem t157541_ok : checkTreeNode 12 85 12 [2,5,8,10,0,1,0,4,11,6,3] [] [] t157541 = true := by
  decide +kernel
def t157540 : CertTree := (.conflictDup 0 3 6 8)
theorem t157540_ok : checkTreeNode 12 85 12 [2,5,8,10,0,1,11,4,0,6,3] [] [] t157540 = true := by
  decide +kernel
def t157539 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t157539_ok : checkTreeNode 12 85 12 [2,5,8,10,11,1,0,4,0,6,3] [] [] t157539 = true := by
  decide +kernel
def t157538 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157538_ok : checkTreeNode 12 85 12 [2,5,8,10,0,1,0,4,0,6,3] [11] [] t157538 = true := by
  decide +kernel
def t117635 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117635_ok : checkTreeNode 12 85 11 [2,7,0,6,0,1,0,4,10,5,3] [] [] t117635 = true := by
  decide +kernel
def t117634 : CertTree := (.dual 9996 [(333,p 0x5cb4a05a4e2d262241483c618830c2),(500,p 0x5cb4a05a4e2d2622414834418820c2),(1667,p 0x18c6)] [])
theorem t117634_ok : checkTreeNode 12 85 11 [2,7,0,6,0,1,10,4,0,5,3] [] [] t117634 = true := by
  decide +kernel
def t117633 : CertTree := (.dual 10002 [(521,p 0x5cb4a0b96730839441c834618830c2),(208,p 0x2e5a5044839839ca34418820c2),(417,p 0x172d282241cc24418818c2)] [])
theorem t117633_ok : checkTreeNode 12 85 11 [2,7,0,6,10,1,0,4,0,5,3] [] [] t117633 = true := by
  decide +kernel
def t117632 : CertTree := (.branch false t157554 [(4,t157555),(6,t157556),(8,t157557)])
theorem t117632_ok : checkTreeNode 12 85 11 [2,7,10,6,0,1,0,4,0,5,3] [] [] t117632 = true := by
  dsimp only [t117632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157554_ok,t157555_ok,t157556_ok,t157557_ok]
  decide +kernel
def t117631 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117631_ok : checkTreeNode 12 85 11 [2,7,0,6,0,1,0,4,0,5,3] [10] [] t117631 = true := by
  decide +kernel
def t117630 : CertTree := (.conflictDup 0 3 8 10)
theorem t117630_ok : checkTreeNode 12 85 11 [2,7,6,0,0,1,0,4,10,5,3] [] [] t117630 = true := by
  decide +kernel
def t117629 : CertTree := (.conflictDup 0 3 5 8)
theorem t117629_ok : checkTreeNode 12 85 11 [2,7,6,0,0,1,10,4,0,5,3] [] [] t117629 = true := by
  decide +kernel
def t117628 : CertTree := (.advance 4 6 t157553)
theorem t117628_ok : checkTreeNode 12 85 11 [2,7,6,0,10,1,0,4,0,5,3] [] [] t117628 = true := by
  dsimp only [t117628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157553_ok]
  decide +kernel
def t117627 : CertTree := (.branch false t157549 [(4,t157550),(6,t157551),(8,t157552)])
theorem t117627_ok : checkTreeNode 12 85 11 [2,7,6,10,0,1,0,4,0,5,3] [] [] t117627 = true := by
  dsimp only [t117627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157549_ok,t157550_ok,t157551_ok,t157552_ok]
  decide +kernel
def t117626 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t117626_ok : checkTreeNode 12 85 11 [2,7,6,0,0,1,0,4,0,5,3] [10] [] t117626 = true := by
  decide +kernel
def t117625 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117625_ok : checkTreeNode 12 85 11 [2,5,0,8,0,1,0,4,10,6,3] [] [] t117625 = true := by
  decide +kernel
def t117624 : CertTree := (.advance 5 7 t157548)
theorem t117624_ok : checkTreeNode 12 85 11 [2,5,0,8,0,1,10,4,0,6,3] [] [] t117624 = true := by
  dsimp only [t117624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157548_ok]
  decide +kernel
def t117623 : CertTree := (.advance 4 6 t157547)
theorem t117623_ok : checkTreeNode 12 85 11 [2,5,0,8,10,1,0,4,0,6,3] [] [] t117623 = true := by
  dsimp only [t117623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157547_ok]
  decide +kernel
def t117622 : CertTree := (.branch false t157543 [(4,t157544),(6,t157545),(8,t157546)])
theorem t117622_ok : checkTreeNode 12 85 11 [2,5,10,8,0,1,0,4,0,6,3] [] [] t117622 = true := by
  dsimp only [t117622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157543_ok,t157544_ok,t157545_ok,t157546_ok]
  decide +kernel
def t117621 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117621_ok : checkTreeNode 12 85 11 [2,5,0,8,0,1,0,4,0,6,3] [10] [] t117621 = true := by
  decide +kernel
def t117620 : CertTree := (.dual 5 [(1,p 0x890730f34420c2104)] [])
theorem t117620_ok : checkTreeNode 12 85 11 [2,5,8,0,0,1,0,4,10,6,3] [] [] t117620 = true := by
  decide +kernel
def t117619 : CertTree := (.conflictDup 0 3 5 8)
theorem t117619_ok : checkTreeNode 12 85 11 [2,5,8,0,0,1,10,4,0,6,3] [] [] t117619 = true := by
  decide +kernel
def t117618 : CertTree := (.advance 4 6 t157542)
theorem t117618_ok : checkTreeNode 12 85 11 [2,5,8,0,10,1,0,4,0,6,3] [] [] t117618 = true := by
  dsimp only [t117618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157542_ok]
  decide +kernel
def t117617 : CertTree := (.branch false t157538 [(4,t157539),(6,t157540),(8,t157541)])
theorem t117617_ok : checkTreeNode 12 85 11 [2,5,8,10,0,1,0,4,0,6,3] [] [] t117617 = true := by
  dsimp only [t117617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157538_ok,t157539_ok,t157540_ok,t157541_ok]
  decide +kernel
def t117616 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t117616_ok : checkTreeNode 12 85 11 [2,5,8,0,0,1,0,4,0,6,3] [10] [] t117616 = true := by
  decide +kernel
def t78734 : CertTree := (.branch false t117631 [(2,t117632),(4,t117633),(6,t117634),(8,t117635)])
theorem t78734_ok : checkTreeNode 12 85 10 [2,7,0,6,0,1,0,4,0,5,3] [] [] t78734 = true := by
  dsimp only [t78734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117631_ok,t117632_ok,t117633_ok,t117634_ok,t117635_ok]
  decide +kernel
def t78733 : CertTree := (.branch false t117626 [(3,t117627),(4,t117628),(6,t117629),(8,t117630)])
theorem t78733_ok : checkTreeNode 12 85 10 [2,7,6,0,0,1,0,4,0,5,3] [] [] t78733 = true := by
  dsimp only [t78733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117626_ok,t117627_ok,t117628_ok,t117629_ok,t117630_ok]
  decide +kernel
def t78732 : CertTree := (.conflictDup 0 3 7 9)
theorem t78732_ok : checkTreeNode 12 85 10 [2,6,5,0,0,1,0,4,9,7,3] [] [] t78732 = true := by
  decide +kernel
def t78731 : CertTree := (.conflictDup 5 7 9 11)
theorem t78731_ok : checkTreeNode 12 85 10 [2,6,5,0,0,1,9,4,0,7,3] [] [] t78731 = true := by
  decide +kernel
def t78730 : CertTree := (.conflictDup 4 6 9 11)
theorem t78730_ok : checkTreeNode 12 85 10 [2,6,5,0,9,1,0,4,0,7,3] [] [] t78730 = true := by
  decide +kernel
def t78729 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78729_ok : checkTreeNode 12 85 10 [2,6,5,9,0,1,0,4,0,7,3] [] [] t78729 = true := by
  decide +kernel
def t78728 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t78728_ok : checkTreeNode 12 85 10 [2,6,5,0,0,1,0,4,0,7,3] [9] [] t78728 = true := by
  decide +kernel
def t78727 : CertTree := (.branch false t117621 [(2,t117622),(4,t117623),(6,t117624),(8,t117625)])
theorem t78727_ok : checkTreeNode 12 85 10 [2,5,0,8,0,1,0,4,0,6,3] [] [] t78727 = true := by
  dsimp only [t78727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117621_ok,t117622_ok,t117623_ok,t117624_ok,t117625_ok]
  decide +kernel
def t78726 : CertTree := (.branch false t117616 [(3,t117617),(4,t117618),(6,t117619),(8,t117620)])
theorem t78726_ok : checkTreeNode 12 85 10 [2,5,8,0,0,1,0,4,0,6,3] [] [] t78726 = true := by
  dsimp only [t78726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117616_ok,t117617_ok,t117618_ok,t117619_ok,t117620_ok]
  decide +kernel
def t42865 : CertTree := (.advance 0 2 t78734)
theorem t42865_ok : checkTreeNode 12 85 9 [2,7,0,6,0,1,0,4,0,5,3] [] [] t42865 = true := by
  dsimp only [t42865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78734_ok]
  decide +kernel
def t42864 : CertTree := (.advance 0 2 t78733)
theorem t42864_ok : checkTreeNode 12 85 9 [2,7,6,0,0,1,0,4,0,5,3] [] [] t42864 = true := by
  dsimp only [t42864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78733_ok]
  decide +kernel
def t42863 : CertTree := (.branch false t78728 [(3,t78729),(4,t78730),(6,t78731),(8,t78732)])
theorem t42863_ok : checkTreeNode 12 85 9 [2,6,5,0,0,1,0,4,0,7,3] [] [] t42863 = true := by
  dsimp only [t42863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78728_ok,t78729_ok,t78730_ok,t78731_ok,t78732_ok]
  decide +kernel
def t42862 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42862_ok : checkTreeNode 12 85 9 [2,5,0,0,0,1,0,4,8,6,3] [] [] t42862 = true := by
  decide +kernel
def t42861 : CertTree := (.conflictDup 5 7 9 11)
theorem t42861_ok : checkTreeNode 12 85 9 [2,5,0,0,0,1,8,4,0,6,3] [] [] t42861 = true := by
  decide +kernel
def t42860 : CertTree := (.conflictDup 4 6 9 11)
theorem t42860_ok : checkTreeNode 12 85 9 [2,5,0,0,8,1,0,4,0,6,3] [] [] t42860 = true := by
  decide +kernel
def t42859 : CertTree := (.advance 9 11 t78727)
theorem t42859_ok : checkTreeNode 12 85 9 [2,5,0,8,0,1,0,4,0,6,3] [] [] t42859 = true := by
  dsimp only [t42859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78727_ok]
  decide +kernel
def t42858 : CertTree := (.advance 9 11 t78726)
theorem t42858_ok : checkTreeNode 12 85 9 [2,5,8,0,0,1,0,4,0,6,3] [] [] t42858 = true := by
  dsimp only [t42858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78726_ok]
  decide +kernel
def t42857 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t42857_ok : checkTreeNode 12 85 9 [2,5,0,0,0,1,0,4,0,6,3] [8] [] t42857 = true := by
  decide +kernel
def t42856 : CertTree := (.conflictDup 1 3 9 11)
theorem t42856_ok : checkTreeNode 12 85 9 [2,5,6,0,0,1,0,4,0,8,3] [] [] t42856 = true := by
  decide +kernel
def t42855 : CertTree := (.dual 10000 [(789,p 0x172d4916a41324e62268c41842082102),(527,p 0x172d4916a41120e61e68841842082102),(263,p 0x5cb5245a904483986922106),(263,p 0xb528314a)] [])
theorem t42855_ok : checkTreeNode 12 85 9 [2,5,6,0,0,1,0,4,8,0,3] [] [] t42855 = true := by
  decide +kernel
def t42854 : CertTree := (.conflictDup 0 3 5 8)
theorem t42854_ok : checkTreeNode 12 85 9 [2,5,6,0,0,1,8,4,0,0,3] [] [] t42854 = true := by
  decide +kernel
def t42853 : CertTree := (.dual 9999 [(769,p 0x175cb4a0992730939478c41862083102),(2308,p 0x5c94a439ce),(769,p 0x2a4a52)] [])
theorem t42853_ok : checkTreeNode 12 85 9 [2,5,6,0,8,1,0,4,0,0,3] [] [] t42853 = true := by
  decide +kernel
def t42852 : CertTree := (.dual 10002 [(1429,p 0x2eb96941120e61e3148),(714,p 0x2e992941120e61a3148)] [])
theorem t42852_ok : checkTreeNode 12 85 9 [2,5,6,8,0,1,0,4,0,0,3] [] [] t42852 = true := by
  decide +kernel
def t42851 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t42851_ok : checkTreeNode 12 85 9 [2,5,6,0,0,1,0,4,0,0,3] [8] [] t42851 = true := by
  decide +kernel
def t21542 : CertTree := (.dual 10000 [(345,p 0x2649cc3c62905922082),(345,p 0x2641cc3c62904922082),(689,p 0x2241cc3c62904922082),(345,p 0x2241cc34629048e1082),(345,p 0x1e39cc34629038a1082)] [])
theorem t21542_ok : checkTreeNode 12 85 8 [2,0,0,6,0,1,0,4,7,5,3] [] [] t21542 = true := by
  decide +kernel
def t21541 : CertTree := (.conflictDup 5 7 9 11)
theorem t21541_ok : checkTreeNode 12 85 8 [2,0,0,6,0,1,7,4,0,5,3] [] [] t21541 = true := by
  decide +kernel
def t21540 : CertTree := (.conflictDup 4 6 9 11)
theorem t21540_ok : checkTreeNode 12 85 8 [2,0,0,6,7,1,0,4,0,5,3] [] [] t21540 = true := by
  decide +kernel
def t21539 : CertTree := (.dual 10003 [(278,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082)] [])
theorem t21539_ok : checkTreeNode 12 85 8 [2,0,7,6,0,1,0,4,0,5,3] [] [] t21539 = true := by
  decide +kernel
def t21538 : CertTree := (.advance 9 11 t42865)
theorem t21538_ok : checkTreeNode 12 85 8 [2,7,0,6,0,1,0,4,0,5,3] [] [] t21538 = true := by
  dsimp only [t21538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42865_ok]
  decide +kernel
def t21537 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21537_ok : checkTreeNode 12 85 8 [2,0,0,6,0,1,0,4,0,5,3] [7] [] t21537 = true := by
  decide +kernel
def t21536 : CertTree := (.dual 10000 [(294,p 0x2e59cc44f1c83162882),(588,p 0x2641cc3cd1883121882),(1177,p 0x1e39cc34910830e1882)] [])
theorem t21536_ok : checkTreeNode 12 85 8 [2,0,6,0,0,1,0,4,7,5,3] [] [] t21536 = true := by
  decide +kernel
def t21535 : CertTree := (.conflictDup 5 7 9 11)
theorem t21535_ok : checkTreeNode 12 85 8 [2,0,6,0,0,1,7,4,0,5,3] [] [] t21535 = true := by
  decide +kernel
def t21534 : CertTree := (.conflictDup 4 6 9 11)
theorem t21534_ok : checkTreeNode 12 85 8 [2,0,6,0,7,1,0,4,0,5,3] [] [] t21534 = true := by
  decide +kernel
def t21533 : CertTree := (.dual 10000 [(172,p 0xb9694172ce622414820a31a3082),(345,p 0xb96941320e61e314818a3122082),(345,p 0xb96941320e61e314814a3122082),(345,p 0xb96941120e61e314814a3122082),(345,p 0x1525282241cc18a5122082)] [])
theorem t21533_ok : checkTreeNode 12 85 8 [2,0,6,7,0,1,0,4,0,5,3] [] [] t21533 = true := by
  decide +kernel
def t21532 : CertTree := (.advance 9 11 t42864)
theorem t21532_ok : checkTreeNode 12 85 8 [2,7,6,0,0,1,0,4,0,5,3] [] [] t21532 = true := by
  dsimp only [t21532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42864_ok]
  decide +kernel
def t21531 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t21531_ok : checkTreeNode 12 85 8 [2,0,6,0,0,1,0,4,0,5,3] [7] [] t21531 = true := by
  decide +kernel
def t21530 : CertTree := (.dual 10000 [(294,p 0x2e59cc44f1c83162882),(588,p 0x2641cc3cd1883121882),(1177,p 0x1e39cc34910830e1882)] [])
theorem t21530_ok : checkTreeNode 12 85 8 [2,0,5,0,0,1,0,4,7,6,3] [] [] t21530 = true := by
  decide +kernel
def t21529 : CertTree := (.dual 10000 [(588,p 0xb96940b49c5a4c44f1c831a2882),(588,p 0x5a5234910830e1882),(589,p 0x525234910830e1882)] [])
theorem t21529_ok : checkTreeNode 12 85 8 [2,0,5,0,0,1,7,4,0,6,3] [] [] t21529 = true := by
  decide +kernel
def t21528 : CertTree := (.dual 8 [(1,p 0xb96941324e610728d1883122082),(1,p 0xa1082)] [])
theorem t21528_ok : checkTreeNode 12 85 8 [2,0,5,0,7,1,0,4,0,6,3] [] [] t21528 = true := by
  decide +kernel
def t21527 : CertTree := (.dual 10000 [(172,p 0xb9694172ce622414820a31a3082),(345,p 0xb96941320e61e314818a3122082),(345,p 0xb96941320e61e314814a3122082),(345,p 0xb96941120e61e314814a3122082),(345,p 0x1525282241cc18a5122082)] [])
theorem t21527_ok : checkTreeNode 12 85 8 [2,0,5,7,0,1,0,4,0,6,3] [] [] t21527 = true := by
  decide +kernel
def t21526 : CertTree := (.conflictDup 0 2 9 11)
theorem t21526_ok : checkTreeNode 12 85 8 [2,7,5,0,0,1,0,4,0,6,3] [] [] t21526 = true := by
  decide +kernel
def t21525 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t21525_ok : checkTreeNode 12 85 8 [2,0,5,0,0,1,0,4,0,6,3] [7] [] t21525 = true := by
  decide +kernel
def t21524 : CertTree := (.advance 0 2 t42863)
theorem t21524_ok : checkTreeNode 12 85 8 [2,6,5,0,0,1,0,4,0,7,3] [] [] t21524 = true := by
  dsimp only [t21524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42863_ok]
  decide +kernel
def t21523 : CertTree := (.conflictDup 1 3 7 9)
theorem t21523_ok : checkTreeNode 12 85 8 [2,6,5,0,0,1,0,4,7,0,3] [] [] t21523 = true := by
  decide +kernel
def t21522 : CertTree := (.conflictDup 1 3 6 8)
theorem t21522_ok : checkTreeNode 12 85 8 [2,6,5,0,0,1,7,4,0,0,3] [] [] t21522 = true := by
  decide +kernel
def t21521 : CertTree := (.conflictDup 0 2 4 6)
theorem t21521_ok : checkTreeNode 12 85 8 [2,6,5,0,7,1,0,4,0,0,3] [] [] t21521 = true := by
  decide +kernel
def t21520 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t21520_ok : checkTreeNode 12 85 8 [2,6,5,7,0,1,0,4,0,0,3] [] [] t21520 = true := by
  decide +kernel
def t21519 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t21519_ok : checkTreeNode 12 85 8 [2,6,5,0,0,1,0,4,0,0,3] [7] [] t21519 = true := by
  decide +kernel
def t21518 : CertTree := (.branch false t42857 [(2,t42858),(3,t42859),(4,t42860),(6,t42861),(8,t42862)])
theorem t21518_ok : checkTreeNode 12 85 8 [2,5,0,0,0,1,0,4,0,6,3] [] [] t21518 = true := by
  dsimp only [t21518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42857_ok,t42858_ok,t42859_ok,t42860_ok,t42861_ok,t42862_ok]
  decide +kernel
def t21517 : CertTree := (.branch false t42851 [(3,t42852),(4,t42853),(6,t42854),(8,t42855),(9,t42856)])
theorem t21517_ok : checkTreeNode 12 85 8 [2,5,6,0,0,1,0,4,0,0,3] [] [] t21517 = true := by
  dsimp only [t21517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42851_ok,t42852_ok,t42853_ok,t42854_ok,t42855_ok,t42856_ok]
  decide +kernel
def t10384 : CertTree := (.dual 9998 [(172,p 0x5cb398ba669a3082),(173,p 0x4c839879a5922082),(862,p 0x44839879a4922082),(517,p 0x44739869638e1882)] [])
theorem t10384_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,4,6,5,3] [] [] t10384 = true := by
  decide +kernel
def t10383 : CertTree := (.dual 10004 [(365,p 0x172d2816938b4989a279e3082),(208,p 0x172d2816938b49889e6922082),(104,p 0x5c94a079a48e1882),(469,p 0xb4a479248e1882),(937,p 0x25291238a1082)] [])
theorem t10383_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,6,4,0,5,3] [] [] t10383 = true := by
  decide +kernel
def t10382 : CertTree := (.dual 10004 [(286,p 0x172d282e59cc28e52269a3082),(428,p 0x172d282241cc20e51a6922082),(572,p 0x172d282241cc1ce51a48e1882),(285,p 0x1238a1082),(572,p 0x38a1082),(286,p 0xa1082)] [])
theorem t10382_ok : checkTreeNode 12 85 7 [2,0,0,0,6,1,0,4,0,5,3] [] [] t10382 = true := by
  decide +kernel
def t10381 : CertTree := (.branch false t21537 [(1,t21538),(2,t21539),(4,t21540),(6,t21541),(8,t21542)])
theorem t10381_ok : checkTreeNode 12 85 7 [2,0,0,6,0,1,0,4,0,5,3] [] [] t10381 = true := by
  dsimp only [t10381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21537_ok,t21538_ok,t21539_ok,t21540_ok,t21541_ok,t21542_ok]
  decide +kernel
def t10380 : CertTree := (.branch false t21531 [(1,t21532),(3,t21533),(4,t21534),(6,t21535),(8,t21536)])
theorem t10380_ok : checkTreeNode 12 85 7 [2,0,6,0,0,1,0,4,0,5,3] [] [] t10380 = true := by
  dsimp only [t10380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21531_ok,t21532_ok,t21533_ok,t21534_ok,t21535_ok,t21536_ok]
  decide +kernel
def t10379 : CertTree := (.conflictDup 0 2 9 11)
theorem t10379_ok : checkTreeNode 12 85 7 [2,6,0,0,0,1,0,4,0,5,3] [] [] t10379 = true := by
  decide +kernel
def t10378 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t10378_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,4,0,5,3] [6] [] t10378 = true := by
  decide +kernel
def t10377 : CertTree := (.branch false t21525 [(1,t21526),(3,t21527),(4,t21528),(6,t21529),(8,t21530)])
theorem t10377_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,4,0,6,3] [] [] t10377 = true := by
  dsimp only [t10377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21525_ok,t21526_ok,t21527_ok,t21528_ok,t21529_ok,t21530_ok]
  decide +kernel
def t10376 : CertTree := (.dual 9998 [(317,p 0x2e5a922d482649cc4cd1883122082),(1032,p 0x2e5a922d482641cc3cd1483122082),(238,p 0xb96a48b520890730d10840e1882),(238,p 0x5a9418a50e1882)] [])
theorem t10376_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,4,6,0,3] [] [] t10376 = true := by
  decide +kernel
def t10375 : CertTree := (.dual 10000 [(346,p 0x2eb96940b49c5a4c4d11c831e3082),(148,p 0x2eb96940b49c5a4c44f1c83122082),(83,p 0x2eb94940949c4a4c3cd1083122082),(82,p 0xbae4a503c91083122082),(659,p 0x2e5a523c910830e1882),(840,p 0x2e4a5210840a1082)] [])
theorem t10375_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,6,4,0,0,3] [] [] t10375 = true := by
  decide +kernel
def t10374 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t10374_ok : checkTreeNode 12 85 7 [2,0,5,0,6,1,0,4,0,0,3] [] [] t10374 = true := by
  decide +kernel
def t10373 : CertTree := (.dual 9999 [(71,p 0x2eb9694172ce622414820a3223882),(61,p 0x2eb96941320e62241481ca31a3082),(1167,p 0x2eb96941320e61e314814a3122082),(61,p 0x2eb96941120e61e314814a3122082),(183,p 0x1725292241cc18a5122082)] [])
theorem t10373_ok : checkTreeNode 12 85 7 [2,0,5,6,0,1,0,4,0,0,3] [] [] t10373 = true := by
  decide +kernel
def t10372 : CertTree := (.branch false t21519 [(3,t21520),(4,t21521),(6,t21522),(8,t21523),(9,t21524)])
theorem t10372_ok : checkTreeNode 12 85 7 [2,6,5,0,0,1,0,4,0,0,3] [] [] t10372 = true := by
  dsimp only [t10372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21519_ok,t21520_ok,t21521_ok,t21522_ok,t21523_ok,t21524_ok]
  decide +kernel
def t10371 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t10371_ok : checkTreeNode 12 85 7 [2,0,5,0,0,1,0,4,0,0,3] [6] [] t10371 = true := by
  decide +kernel
def t10370 : CertTree := (.advance 0 2 t21518)
theorem t10370_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,4,0,6,3] [] [] t10370 = true := by
  dsimp only [t10370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21518_ok]
  decide +kernel
def t10369 : CertTree := (.dual 9999 [(429,p 0x2e5a922d482649cc44d34418820c2),(285,p 0x2e5a922d482649cc44d24418820c2),(572,p 0x2e5a922d482241cc3cd24418820c2),(285,p 0x2e5a922d482241cc3cd24418818c2),(286,p 0xb528314a)] [])
theorem t10369_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,4,6,0,3] [] [] t10369 = true := by
  decide +kernel
def t10368 : CertTree := (.conflictDup 0 2 5 7)
theorem t10368_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,6,4,0,0,3] [] [] t10368 = true := by
  decide +kernel
def t10367 : CertTree := (.conflictDup 0 2 4 6)
theorem t10367_ok : checkTreeNode 12 85 7 [2,5,0,0,6,1,0,4,0,0,3] [] [] t10367 = true := by
  decide +kernel
def t10366 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2),(833,p 0x5294)] [])
theorem t10366_ok : checkTreeNode 12 85 7 [2,5,0,6,0,1,0,4,0,0,3] [] [] t10366 = true := by
  decide +kernel
def t10365 : CertTree := (.advance 0 2 t21517)
theorem t10365_ok : checkTreeNode 12 85 7 [2,5,6,0,0,1,0,4,0,0,3] [] [] t10365 = true := by
  dsimp only [t10365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21517_ok]
  decide +kernel
def t10364 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t10364_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,4,0,0,3] [6] [] t10364 = true := by
  decide +kernel
def t4226 : CertTree := (.branch false t10378 [(1,t10379),(2,t10380),(3,t10381),(4,t10382),(6,t10383),(8,t10384)])
theorem t4226_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,4,0,5,3] [] [] t4226 = true := by
  dsimp only [t4226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10378_ok,t10379_ok,t10380_ok,t10381_ok,t10382_ok,t10383_ok,t10384_ok]
  decide +kernel
def t4225 : CertTree := (.dual 10002 [(333,p 0x5cb5245a904c939889a6922082),(667,p 0x5cb5245a904c839879a5922082),(667,p 0x5cb5245a904c839869a48e1882),(666,p 0x14a50a1082)] [])
theorem t4225_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,4,5,0,3] [] [] t4225 = true := by
  decide +kernel
def t4224 : CertTree := (.dual 9998 [(375,p 0x5d72d2816938b4989a279a3082),(312,p 0x5d72d2816938b49889e6922082),(250,p 0x5cb4a469638e1882),(438,p 0x5c94a459238e1882),(187,p 0x1725291238e1882),(438,p 0x5a9410840a1082)] [])
theorem t4224_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,5,4,0,0,3] [] [] t4224 = true := by
  decide +kernel
def t4223 : CertTree := (.dual 9998 [(476,p 0x5d72d282e59cc2ce52269a3082),(238,p 0x5d72d282649cc20e51a69a3082),(476,p 0x5d325281238a1082),(953,p 0xb52838a1082)] [])
theorem t4223_ok : checkTreeNode 12 85 6 [2,0,0,0,5,1,0,4,0,0,3] [] [] t4223 = true := by
  decide +kernel
def t4222 : CertTree := (.dual 10004 [(556,p 0x5d72d282e59cc44829069a3082),(555,p 0x5d72d282241cc3462904922082),(1111,p 0xa5281084)] [])
theorem t4222_ok : checkTreeNode 12 85 6 [2,0,0,5,0,1,0,4,0,0,3] [] [] t4222 = true := by
  decide +kernel
def t4221 : CertTree := (.branch false t10371 [(1,t10372),(3,t10373),(4,t10374),(6,t10375),(8,t10376),(9,t10377)])
theorem t4221_ok : checkTreeNode 12 85 6 [2,0,5,0,0,1,0,4,0,0,3] [] [] t4221 = true := by
  dsimp only [t4221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10371_ok,t10372_ok,t10373_ok,t10374_ok,t10375_ok,t10376_ok,t10377_ok]
  decide +kernel
def t4220 : CertTree := (.branch false t10364 [(2,t10365),(3,t10366),(4,t10367),(6,t10368),(8,t10369),(9,t10370)])
theorem t4220_ok : checkTreeNode 12 85 6 [2,5,0,0,0,1,0,4,0,0,3] [] [] t4220 = true := by
  dsimp only [t4220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10364_ok,t10365_ok,t10366_ok,t10367_ok,t10368_ok,t10369_ok,t10370_ok]
  decide +kernel
def t4219 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e6962882),(1,p 0xbae5a504c839879a5922082),(2,p 0xbae5a5044839879a4922082),(3,p 0x2e5a5244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t4219_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,4,0,0,3] [5] [] t4219 = true := by
  decide +kernel
def t1481 : CertTree := (.branch false t4219 [(1,t4220),(2,t4221),(3,t4222),(4,t4223),(6,t4224),(8,t4225),(9,t4226)])
theorem t1481_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,4,0,0,3] [] [] t1481 = true := by
  dsimp only [t1481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4219_ok,t4220_ok,t4221_ok,t4222_ok,t4223_ok,t4224_ok,t4225_ok,t4226_ok]
  decide +kernel
end Pure12L85
