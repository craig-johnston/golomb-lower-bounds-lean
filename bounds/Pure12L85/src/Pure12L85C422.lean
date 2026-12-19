import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201605 : CertTree := (.conflictDup 0 3 8 11)
theorem t201605_ok : checkTreeNode 12 85 14 [2,6,12,11,0,1,9,5,13,4,3] [] [] t201605 = true := by
  decide +kernel
def t201604 : CertTree := (.conflictDup 4 6 6 8)
theorem t201604_ok : checkTreeNode 12 85 14 [2,6,12,11,13,1,9,5,0,4,3] [] [] t201604 = true := by
  decide +kernel
def t201603 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t201603_ok : checkTreeNode 12 85 14 [2,6,12,11,0,1,9,5,0,4,3] [13] [] t201603 = true := by
  decide +kernel
def t201602 : CertTree := (.conflictDup 1 3 8 10)
theorem t201602_ok : checkTreeNode 12 85 14 [2,6,11,12,9,1,0,5,13,4,3] [] [] t201602 = true := by
  decide +kernel
def t201601 : CertTree := (.conflictDup 0 3 5 8)
theorem t201601_ok : checkTreeNode 12 85 14 [2,6,11,12,9,1,13,5,0,4,3] [] [] t201601 = true := by
  decide +kernel
def t201600 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201600_ok : checkTreeNode 12 85 14 [2,6,11,12,9,1,0,5,0,4,3] [13] [] t201600 = true := by
  decide +kernel
def t201599 : CertTree := (.conflictDup 0 3 8 11)
theorem t201599_ok : checkTreeNode 12 85 14 [2,6,12,9,0,1,10,5,13,4,3] [] [] t201599 = true := by
  decide +kernel
def t201598 : CertTree := (.conflictDup 0 4 4 8)
theorem t201598_ok : checkTreeNode 12 85 14 [2,6,12,9,13,1,10,5,0,4,3] [] [] t201598 = true := by
  decide +kernel
def t201597 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t201597_ok : checkTreeNode 12 85 14 [2,6,12,9,0,1,10,5,0,4,3] [13] [] t201597 = true := by
  decide +kernel
def t201596 : CertTree := (.conflictDup 3 5 8 11)
theorem t201596_ok : checkTreeNode 12 85 14 [2,6,10,9,11,1,0,5,13,4,3] [] [] t201596 = true := by
  decide +kernel
def t201595 : CertTree := (.conflictDup 0 3 6 8)
theorem t201595_ok : checkTreeNode 12 85 14 [2,6,10,9,11,1,13,5,0,4,3] [] [] t201595 = true := by
  decide +kernel
def t201594 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201594_ok : checkTreeNode 12 85 14 [2,6,10,9,11,1,0,5,0,4,3] [13] [] t201594 = true := by
  decide +kernel
def t201593 : CertTree := (.conflictDup 0 3 8 10)
theorem t201593_ok : checkTreeNode 12 85 14 [2,6,9,12,10,1,0,5,13,4,3] [] [] t201593 = true := by
  decide +kernel
def t201592 : CertTree := (.conflictDup 0 4 4 8)
theorem t201592_ok : checkTreeNode 12 85 14 [2,6,9,12,10,1,13,5,0,4,3] [] [] t201592 = true := by
  decide +kernel
def t201591 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201591_ok : checkTreeNode 12 85 14 [2,6,9,12,10,1,0,5,0,4,3] [13] [] t201591 = true := by
  decide +kernel
def t201590 : CertTree := (.conflictDup 0 3 8 10)
theorem t201590_ok : checkTreeNode 12 85 14 [2,6,9,10,11,1,0,5,13,4,3] [] [] t201590 = true := by
  decide +kernel
def t201589 : CertTree := (.conflictDup 2 4 5 8)
theorem t201589_ok : checkTreeNode 12 85 14 [2,6,9,10,11,1,13,5,0,4,3] [] [] t201589 = true := by
  decide +kernel
def t201588 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201588_ok : checkTreeNode 12 85 14 [2,6,9,10,11,1,0,5,0,4,3] [13] [] t201588 = true := by
  decide +kernel
def t186487 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186487_ok : checkTreeNode 12 85 13 [2,6,0,11,0,1,9,5,12,4,3] [] [] t186487 = true := by
  decide +kernel
def t186486 : CertTree := (.dual 10005 [(667,p 0x172d2816938b4985a4a3c618830c2),(1333,p 0x18c6)] [])
theorem t186486_ok : checkTreeNode 12 85 13 [2,6,0,11,12,1,9,5,0,4,3] [] [] t186486 = true := by
  decide +kernel
def t186485 : CertTree := (.branch false t201603 [(4,t201604),(8,t201605)])
theorem t186485_ok : checkTreeNode 12 85 13 [2,6,12,11,0,1,9,5,0,4,3] [] [] t186485 = true := by
  dsimp only [t186485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201603_ok,t201604_ok,t201605_ok]
  decide +kernel
def t186484 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186484_ok : checkTreeNode 12 85 13 [2,6,0,11,0,1,9,5,0,4,3] [12] [] t186484 = true := by
  decide +kernel
def t186483 : CertTree := (.conflictDup 3 6 7 10)
theorem t186483_ok : checkTreeNode 12 85 13 [2,6,0,11,9,1,0,5,12,4,3] [] [] t186483 = true := by
  decide +kernel
def t186482 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t186482_ok : checkTreeNode 12 85 13 [2,6,0,11,9,1,12,5,0,4,3] [] [] t186482 = true := by
  decide +kernel
def t186481 : CertTree := (.conflictDup 0 3 3 5)
theorem t186481_ok : checkTreeNode 12 85 13 [2,6,12,11,9,1,0,5,0,4,3] [] [] t186481 = true := by
  decide +kernel
def t186480 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186480_ok : checkTreeNode 12 85 13 [2,6,0,11,9,1,0,5,0,4,3] [12] [] t186480 = true := by
  decide +kernel
def t186479 : CertTree := (.conflictDup 0 3 8 11)
theorem t186479_ok : checkTreeNode 12 85 13 [2,6,11,0,9,1,0,5,12,4,3] [] [] t186479 = true := by
  decide +kernel
def t186478 : CertTree := (.conflictDup 1 3 6 8)
theorem t186478_ok : checkTreeNode 12 85 13 [2,6,11,0,9,1,12,5,0,4,3] [] [] t186478 = true := by
  decide +kernel
def t186477 : CertTree := (.branch false t201600 [(6,t201601),(8,t201602)])
theorem t186477_ok : checkTreeNode 12 85 13 [2,6,11,12,9,1,0,5,0,4,3] [] [] t186477 = true := by
  dsimp only [t186477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201600_ok,t201601_ok,t201602_ok]
  decide +kernel
def t186476 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186476_ok : checkTreeNode 12 85 13 [2,6,11,0,9,1,0,5,0,4,3] [12] [] t186476 = true := by
  decide +kernel
def t186475 : CertTree := (.conflictDup 5 8 8 10)
theorem t186475_ok : checkTreeNode 12 85 13 [2,6,0,9,0,1,10,5,12,4,3] [] [] t186475 = true := by
  decide +kernel
def t186474 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t186474_ok : checkTreeNode 12 85 13 [2,6,0,9,12,1,10,5,0,4,3] [] [] t186474 = true := by
  decide +kernel
def t186473 : CertTree := (.branch false t201597 [(4,t201598),(8,t201599)])
theorem t186473_ok : checkTreeNode 12 85 13 [2,6,12,9,0,1,10,5,0,4,3] [] [] t186473 = true := by
  dsimp only [t186473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201597_ok,t201598_ok,t201599_ok]
  decide +kernel
def t186472 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186472_ok : checkTreeNode 12 85 13 [2,6,0,9,0,1,10,5,0,4,3] [12] [] t186472 = true := by
  decide +kernel
def t186471 : CertTree := (.conflictDup 3 5 8 11)
theorem t186471_ok : checkTreeNode 12 85 13 [2,6,0,9,10,1,0,5,12,4,3] [] [] t186471 = true := by
  decide +kernel
def t186470 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t186470_ok : checkTreeNode 12 85 13 [2,6,0,9,10,1,12,5,0,4,3] [] [] t186470 = true := by
  decide +kernel
def t186469 : CertTree := (.conflictDup 0 3 3 6)
theorem t186469_ok : checkTreeNode 12 85 13 [2,6,12,9,10,1,0,5,0,4,3] [] [] t186469 = true := by
  decide +kernel
def t186468 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186468_ok : checkTreeNode 12 85 13 [2,6,0,9,10,1,0,5,0,4,3] [12] [] t186468 = true := by
  decide +kernel
def t186467 : CertTree := (.branch false t201594 [(6,t201595),(8,t201596)])
theorem t186467_ok : checkTreeNode 12 85 13 [2,6,10,9,11,1,0,5,0,4,3] [] [] t186467 = true := by
  dsimp only [t186467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201594_ok,t201595_ok,t201596_ok]
  decide +kernel
def t186466 : CertTree := (.conflictDup 0 3 7 9)
theorem t186466_ok : checkTreeNode 12 85 13 [2,6,9,0,10,1,0,5,12,4,3] [] [] t186466 = true := by
  decide +kernel
def t186465 : CertTree := (.conflictDup 0 3 6 8)
theorem t186465_ok : checkTreeNode 12 85 13 [2,6,9,0,10,1,12,5,0,4,3] [] [] t186465 = true := by
  decide +kernel
def t186464 : CertTree := (.branch false t201591 [(6,t201592),(8,t201593)])
theorem t186464_ok : checkTreeNode 12 85 13 [2,6,9,12,10,1,0,5,0,4,3] [] [] t186464 = true := by
  dsimp only [t186464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201591_ok,t201592_ok,t201593_ok]
  decide +kernel
def t186463 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186463_ok : checkTreeNode 12 85 13 [2,6,9,0,10,1,0,5,0,4,3] [12] [] t186463 = true := by
  decide +kernel
def t186462 : CertTree := (.branch false t201588 [(6,t201589),(8,t201590)])
theorem t186462_ok : checkTreeNode 12 85 13 [2,6,9,10,11,1,0,5,0,4,3] [] [] t186462 = true := by
  dsimp only [t186462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201588_ok,t201589_ok,t201590_ok]
  decide +kernel
def t157632 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t157632_ok : checkTreeNode 12 85 12 [2,8,0,6,0,1,0,11,5,4,3] [] [] t157632 = true := by
  decide +kernel
def t157631 : CertTree := (.conflictDup 5 7 8 11)
theorem t157631_ok : checkTreeNode 12 85 12 [2,8,0,6,0,1,11,0,5,4,3] [] [] t157631 = true := by
  decide +kernel
def t157630 : CertTree := (.conflictDup 4 6 8 11)
theorem t157630_ok : checkTreeNode 12 85 12 [2,8,0,6,11,1,0,0,5,4,3] [] [] t157630 = true := by
  decide +kernel
def t157629 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e3148),(1428,p 0x113c7398314a)] [])
theorem t157629_ok : checkTreeNode 12 85 12 [2,8,11,6,0,1,0,0,5,4,3] [] [] t157629 = true := by
  decide +kernel
def t157628 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t157628_ok : checkTreeNode 12 85 12 [2,8,0,6,0,1,0,0,5,4,3] [11] [] t157628 = true := by
  decide +kernel
def t157627 : CertTree := (.conflictDup 2 4 8 10)
theorem t157627_ok : checkTreeNode 12 85 12 [2,8,9,6,0,1,0,5,11,4,3] [] [] t157627 = true := by
  decide +kernel
def t157626 : CertTree := (.conflictDup 1 3 5 8)
theorem t157626_ok : checkTreeNode 12 85 12 [2,8,9,6,0,1,11,5,0,4,3] [] [] t157626 = true := by
  decide +kernel
def t157625 : CertTree := (.conflictDup 1 3 3 5)
theorem t157625_ok : checkTreeNode 12 85 12 [2,8,9,6,11,1,0,5,0,4,3] [] [] t157625 = true := by
  decide +kernel
def t157624 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157624_ok : checkTreeNode 12 85 12 [2,8,9,6,0,1,0,5,0,4,3] [11] [] t157624 = true := by
  decide +kernel
def t157623 : CertTree := (.conflictDup 2 4 8 10)
theorem t157623_ok : checkTreeNode 12 85 12 [2,8,6,9,0,1,0,5,11,4,3] [] [] t157623 = true := by
  decide +kernel
def t157622 : CertTree := (.conflictDup 0 3 6 8)
theorem t157622_ok : checkTreeNode 12 85 12 [2,8,6,9,0,1,11,5,0,4,3] [] [] t157622 = true := by
  decide +kernel
def t157621 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t157621_ok : checkTreeNode 12 85 12 [2,8,6,9,11,1,0,5,0,4,3] [] [] t157621 = true := by
  decide +kernel
def t157620 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157620_ok : checkTreeNode 12 85 12 [2,8,6,9,0,1,0,5,0,4,3] [11] [] t157620 = true := by
  decide +kernel
def t157619 : CertTree := (.conflictDup 5 8 8 10)
theorem t157619_ok : checkTreeNode 12 85 12 [2,6,0,0,0,1,9,5,11,4,3] [] [] t157619 = true := by
  decide +kernel
def t157618 : CertTree := (.dual 5 [(1,p 0xb94940d1c318818c2),(2,p 0x1218c6)] [])
theorem t157618_ok : checkTreeNode 12 85 12 [2,6,0,0,11,1,9,5,0,4,3] [] [] t157618 = true := by
  decide +kernel
def t157617 : CertTree := (.branch false t186484 [(2,t186485),(4,t186486),(8,t186487)])
theorem t157617_ok : checkTreeNode 12 85 12 [2,6,0,11,0,1,9,5,0,4,3] [] [] t157617 = true := by
  dsimp only [t157617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186484_ok,t186485_ok,t186486_ok,t186487_ok]
  decide +kernel
def t157616 : CertTree := (.dual 10004 [(667,p 0x5cb4a05a4e2d262278c41842082102),(2000,p 0x25291a2108)] [])
theorem t157616_ok : checkTreeNode 12 85 12 [2,6,11,0,0,1,9,5,0,4,3] [] [] t157616 = true := by
  decide +kernel
def t157615 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t157615_ok : checkTreeNode 12 85 12 [2,6,0,0,0,1,9,5,0,4,3] [11] [] t157615 = true := by
  decide +kernel
def t157614 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t157614_ok : checkTreeNode 12 85 12 [2,6,0,0,9,1,0,5,11,4,3] [] [] t157614 = true := by
  decide +kernel
def t157613 : CertTree := (.dual 5 [(1,p 0xb94940d1c318818c2),(2,p 0x1218c6)] [])
theorem t157613_ok : checkTreeNode 12 85 12 [2,6,0,0,9,1,11,5,0,4,3] [] [] t157613 = true := by
  decide +kernel
def t157612 : CertTree := (.branch false t186480 [(2,t186481),(6,t186482),(8,t186483)])
theorem t157612_ok : checkTreeNode 12 85 12 [2,6,0,11,9,1,0,5,0,4,3] [] [] t157612 = true := by
  dsimp only [t157612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186480_ok,t186481_ok,t186482_ok,t186483_ok]
  decide +kernel
def t157611 : CertTree := (.branch false t186476 [(3,t186477),(6,t186478),(8,t186479)])
theorem t157611_ok : checkTreeNode 12 85 12 [2,6,11,0,9,1,0,5,0,4,3] [] [] t157611 = true := by
  dsimp only [t157611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186476_ok,t186477_ok,t186478_ok,t186479_ok]
  decide +kernel
def t157610 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157610_ok : checkTreeNode 12 85 12 [2,6,0,0,9,1,0,5,0,4,3] [11] [] t157610 = true := by
  decide +kernel
def t157609 : CertTree := (.branch false t186472 [(2,t186473),(4,t186474),(8,t186475)])
theorem t157609_ok : checkTreeNode 12 85 12 [2,6,0,9,0,1,10,5,0,4,3] [] [] t157609 = true := by
  dsimp only [t157609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186472_ok,t186473_ok,t186474_ok,t186475_ok]
  decide +kernel
def t157608 : CertTree := (.branch false t186468 [(2,t186469),(6,t186470),(8,t186471)])
theorem t157608_ok : checkTreeNode 12 85 12 [2,6,0,9,10,1,0,5,0,4,3] [] [] t157608 = true := by
  dsimp only [t157608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186468_ok,t186469_ok,t186470_ok,t186471_ok]
  decide +kernel
def t157607 : CertTree := (.conflictDup 0 3 8 11)
theorem t157607_ok : checkTreeNode 12 85 12 [2,6,10,9,0,1,0,5,11,4,3] [] [] t157607 = true := by
  decide +kernel
def t157606 : CertTree := (.conflictDup 1 3 6 8)
theorem t157606_ok : checkTreeNode 12 85 12 [2,6,10,9,0,1,11,5,0,4,3] [] [] t157606 = true := by
  decide +kernel
def t157605 : CertTree := (.advance 4 6 t186467)
theorem t157605_ok : checkTreeNode 12 85 12 [2,6,10,9,11,1,0,5,0,4,3] [] [] t157605 = true := by
  dsimp only [t157605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186467_ok]
  decide +kernel
def t157604 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157604_ok : checkTreeNode 12 85 12 [2,6,10,9,0,1,0,5,0,4,3] [11] [] t157604 = true := by
  decide +kernel
def t157603 : CertTree := (.branch false t186463 [(3,t186464),(6,t186465),(8,t186466)])
theorem t157603_ok : checkTreeNode 12 85 12 [2,6,9,0,10,1,0,5,0,4,3] [] [] t157603 = true := by
  dsimp only [t157603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186463_ok,t186464_ok,t186465_ok,t186466_ok]
  decide +kernel
def t157602 : CertTree := (.conflictDup 1 3 8 10)
theorem t157602_ok : checkTreeNode 12 85 12 [2,6,9,10,0,1,0,5,11,4,3] [] [] t157602 = true := by
  decide +kernel
def t157601 : CertTree := (.conflictDup 0 3 5 8)
theorem t157601_ok : checkTreeNode 12 85 12 [2,6,9,10,0,1,11,5,0,4,3] [] [] t157601 = true := by
  decide +kernel
def t157600 : CertTree := (.advance 4 6 t186462)
theorem t157600_ok : checkTreeNode 12 85 12 [2,6,9,10,11,1,0,5,0,4,3] [] [] t157600 = true := by
  dsimp only [t157600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186462_ok]
  decide +kernel
def t157599 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t157599_ok : checkTreeNode 12 85 12 [2,6,9,10,0,1,0,5,0,4,3] [11] [] t157599 = true := by
  decide +kernel
def t117684 : CertTree := (.branch false t157628 [(2,t157629),(4,t157630),(6,t157631),(7,t157632)])
theorem t117684_ok : checkTreeNode 12 85 11 [2,8,0,6,0,1,0,0,5,4,3] [] [] t117684 = true := by
  dsimp only [t117684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157628_ok,t157629_ok,t157630_ok,t157631_ok,t157632_ok]
  decide +kernel
def t117683 : CertTree := (.branch false t157624 [(4,t157625),(6,t157626),(8,t157627)])
theorem t117683_ok : checkTreeNode 12 85 11 [2,8,9,6,0,1,0,5,0,4,3] [] [] t117683 = true := by
  dsimp only [t117683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157624_ok,t157625_ok,t157626_ok,t157627_ok]
  decide +kernel
def t117682 : CertTree := (.conflictDup 0 3 8 11)
theorem t117682_ok : checkTreeNode 12 85 11 [2,9,6,8,0,1,0,5,10,4,3] [] [] t117682 = true := by
  decide +kernel
def t117681 : CertTree := (.conflictDup 1 3 6 8)
theorem t117681_ok : checkTreeNode 12 85 11 [2,9,6,8,0,1,10,5,0,4,3] [] [] t117681 = true := by
  decide +kernel
def t117680 : CertTree := (.conflictDup 0 2 4 6)
theorem t117680_ok : checkTreeNode 12 85 11 [2,9,6,8,10,1,0,5,0,4,3] [] [] t117680 = true := by
  decide +kernel
def t117679 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t117679_ok : checkTreeNode 12 85 11 [2,9,6,8,0,1,0,5,0,4,3] [10] [] t117679 = true := by
  decide +kernel
def t117678 : CertTree := (.branch false t157620 [(4,t157621),(6,t157622),(8,t157623)])
theorem t117678_ok : checkTreeNode 12 85 11 [2,8,6,9,0,1,0,5,0,4,3] [] [] t117678 = true := by
  dsimp only [t117678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157620_ok,t157621_ok,t157622_ok,t157623_ok]
  decide +kernel
def t117677 : CertTree := (.branch false t157615 [(2,t157616),(3,t157617),(4,t157618),(8,t157619)])
theorem t117677_ok : checkTreeNode 12 85 11 [2,6,0,0,0,1,9,5,0,4,3] [] [] t117677 = true := by
  dsimp only [t117677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157615_ok,t157616_ok,t157617_ok,t157618_ok,t157619_ok]
  decide +kernel
def t117676 : CertTree := (.branch false t157610 [(2,t157611),(3,t157612),(6,t157613),(8,t157614)])
theorem t117676_ok : checkTreeNode 12 85 11 [2,6,0,0,9,1,0,5,0,4,3] [] [] t117676 = true := by
  dsimp only [t117676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157610_ok,t157611_ok,t157612_ok,t157613_ok,t157614_ok]
  decide +kernel
def t117675 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117675_ok : checkTreeNode 12 85 11 [2,6,0,9,0,1,0,5,10,4,3] [] [] t117675 = true := by
  decide +kernel
def t117674 : CertTree := (.advance 5 7 t157609)
theorem t117674_ok : checkTreeNode 12 85 11 [2,6,0,9,0,1,10,5,0,4,3] [] [] t117674 = true := by
  dsimp only [t117674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157609_ok]
  decide +kernel
def t117673 : CertTree := (.advance 4 6 t157608)
theorem t117673_ok : checkTreeNode 12 85 11 [2,6,0,9,10,1,0,5,0,4,3] [] [] t117673 = true := by
  dsimp only [t117673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157608_ok]
  decide +kernel
def t117672 : CertTree := (.branch false t157604 [(4,t157605),(6,t157606),(8,t157607)])
theorem t117672_ok : checkTreeNode 12 85 11 [2,6,10,9,0,1,0,5,0,4,3] [] [] t117672 = true := by
  dsimp only [t117672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157604_ok,t157605_ok,t157606_ok,t157607_ok]
  decide +kernel
def t117671 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117671_ok : checkTreeNode 12 85 11 [2,6,0,9,0,1,0,5,0,4,3] [10] [] t117671 = true := by
  decide +kernel
def t117670 : CertTree := (.conflictDup 0 3 8 11)
theorem t117670_ok : checkTreeNode 12 85 11 [2,6,9,0,0,1,0,5,10,4,3] [] [] t117670 = true := by
  decide +kernel
def t117669 : CertTree := (.conflictDup 1 3 6 8)
theorem t117669_ok : checkTreeNode 12 85 11 [2,6,9,0,0,1,10,5,0,4,3] [] [] t117669 = true := by
  decide +kernel
def t117668 : CertTree := (.advance 4 6 t157603)
theorem t117668_ok : checkTreeNode 12 85 11 [2,6,9,0,10,1,0,5,0,4,3] [] [] t117668 = true := by
  dsimp only [t117668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157603_ok]
  decide +kernel
def t117667 : CertTree := (.branch false t157599 [(4,t157600),(6,t157601),(8,t157602)])
theorem t117667_ok : checkTreeNode 12 85 11 [2,6,9,10,0,1,0,5,0,4,3] [] [] t117667 = true := by
  dsimp only [t117667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157599_ok,t157600_ok,t157601_ok,t157602_ok]
  decide +kernel
def t117666 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t117666_ok : checkTreeNode 12 85 11 [2,6,9,0,0,1,0,5,0,4,3] [10] [] t117666 = true := by
  decide +kernel
def t78812 : CertTree := (.advance 0 2 t117684)
theorem t78812_ok : checkTreeNode 12 85 10 [2,8,0,6,0,1,0,0,5,4,3] [] [] t78812 = true := by
  dsimp only [t78812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117684_ok]
  decide +kernel
def t78811 : CertTree := (.dual 4 [(1,p 0x890730d18a41220c4)] [])
theorem t78811_ok : checkTreeNode 12 85 10 [2,8,0,6,0,1,0,5,9,4,3] [] [] t78811 = true := by
  decide +kernel
def t78810 : CertTree := (.conflictDup 0 2 5 7)
theorem t78810_ok : checkTreeNode 12 85 10 [2,8,0,6,0,1,9,5,0,4,3] [] [] t78810 = true := by
  decide +kernel
def t78809 : CertTree := (.conflictDup 0 2 4 6)
theorem t78809_ok : checkTreeNode 12 85 10 [2,8,0,6,9,1,0,5,0,4,3] [] [] t78809 = true := by
  decide +kernel
def t78808 : CertTree := (.advance 0 2 t117683)
theorem t78808_ok : checkTreeNode 12 85 10 [2,8,9,6,0,1,0,5,0,4,3] [] [] t78808 = true := by
  dsimp only [t78808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117683_ok]
  decide +kernel
def t78807 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78807_ok : checkTreeNode 12 85 10 [2,8,0,6,0,1,0,5,0,4,3] [9] [] t78807 = true := by
  decide +kernel
def t78806 : CertTree := (.conflictDup 2 4 7 9)
theorem t78806_ok : checkTreeNode 12 85 10 [2,0,6,8,0,1,0,5,9,4,3] [] [] t78806 = true := by
  decide +kernel
def t78805 : CertTree := (.conflictDup 2 4 6 8)
theorem t78805_ok : checkTreeNode 12 85 10 [2,0,6,8,0,1,9,5,0,4,3] [] [] t78805 = true := by
  decide +kernel
def t78804 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t78804_ok : checkTreeNode 12 85 10 [2,0,6,8,9,1,0,5,0,4,3] [] [] t78804 = true := by
  decide +kernel
def t78803 : CertTree := (.branch false t117679 [(4,t117680),(6,t117681),(8,t117682)])
theorem t78803_ok : checkTreeNode 12 85 10 [2,9,6,8,0,1,0,5,0,4,3] [] [] t78803 = true := by
  dsimp only [t78803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117679_ok,t117680_ok,t117681_ok,t117682_ok]
  decide +kernel
def t78802 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t78802_ok : checkTreeNode 12 85 10 [2,0,6,8,0,1,0,5,0,4,3] [9] [] t78802 = true := by
  decide +kernel
def t78801 : CertTree := (.conflictDup 0 3 8 11)
theorem t78801_ok : checkTreeNode 12 85 10 [2,8,6,0,0,1,0,5,9,4,3] [] [] t78801 = true := by
  decide +kernel
def t78800 : CertTree := (.conflictDup 1 3 6 8)
theorem t78800_ok : checkTreeNode 12 85 10 [2,8,6,0,0,1,9,5,0,4,3] [] [] t78800 = true := by
  decide +kernel
def t78799 : CertTree := (.conflictDup 0 2 4 6)
theorem t78799_ok : checkTreeNode 12 85 10 [2,8,6,0,9,1,0,5,0,4,3] [] [] t78799 = true := by
  decide +kernel
def t78798 : CertTree := (.advance 0 2 t117678)
theorem t78798_ok : checkTreeNode 12 85 10 [2,8,6,9,0,1,0,5,0,4,3] [] [] t78798 = true := by
  dsimp only [t78798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117678_ok]
  decide +kernel
def t78797 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t78797_ok : checkTreeNode 12 85 10 [2,8,6,0,0,1,0,5,0,4,3] [9] [] t78797 = true := by
  decide +kernel
def t78796 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t78796_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,0,5,9,4,3] [] [] t78796 = true := by
  decide +kernel
def t78795 : CertTree := (.advance 5 7 t117677)
theorem t78795_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,9,5,0,4,3] [] [] t78795 = true := by
  dsimp only [t78795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117677_ok]
  decide +kernel
def t78794 : CertTree := (.advance 4 6 t117676)
theorem t78794_ok : checkTreeNode 12 85 10 [2,6,0,0,9,1,0,5,0,4,3] [] [] t78794 = true := by
  dsimp only [t78794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117676_ok]
  decide +kernel
def t78793 : CertTree := (.branch false t117671 [(2,t117672),(4,t117673),(6,t117674),(8,t117675)])
theorem t78793_ok : checkTreeNode 12 85 10 [2,6,0,9,0,1,0,5,0,4,3] [] [] t78793 = true := by
  dsimp only [t78793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117671_ok,t117672_ok,t117673_ok,t117674_ok,t117675_ok]
  decide +kernel
def t78792 : CertTree := (.branch false t117666 [(3,t117667),(4,t117668),(6,t117669),(8,t117670)])
theorem t78792_ok : checkTreeNode 12 85 10 [2,6,9,0,0,1,0,5,0,4,3] [] [] t78792 = true := by
  dsimp only [t78792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117666_ok,t117667_ok,t117668_ok,t117669_ok,t117670_ok]
  decide +kernel
def t78791 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t78791_ok : checkTreeNode 12 85 10 [2,6,0,0,0,1,0,5,0,4,3] [9] [] t78791 = true := by
  decide +kernel
def t42924 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t42924_ok : checkTreeNode 12 85 9 [2,0,0,6,0,1,0,8,5,4,3] [] [] t42924 = true := by
  decide +kernel
def t42923 : CertTree := (.conflictDup 5 7 8 10)
theorem t42923_ok : checkTreeNode 12 85 9 [2,0,0,6,0,1,8,0,5,4,3] [] [] t42923 = true := by
  decide +kernel
def t42922 : CertTree := (.conflictDup 4 6 8 10)
theorem t42922_ok : checkTreeNode 12 85 9 [2,0,0,6,8,1,0,0,5,4,3] [] [] t42922 = true := by
  decide +kernel
def t42921 : CertTree := (.dual 10 [(1,p 0x5d324e61e394818a3122082),(1,p 0x99e39cc18a50e1882)] [])
theorem t42921_ok : checkTreeNode 12 85 9 [2,0,8,6,0,1,0,0,5,4,3] [] [] t42921 = true := by
  decide +kernel
def t42920 : CertTree := (.advance 8 10 t78812)
theorem t42920_ok : checkTreeNode 12 85 9 [2,8,0,6,0,1,0,0,5,4,3] [] [] t42920 = true := by
  dsimp only [t42920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78812_ok]
  decide +kernel
def t42919 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t42919_ok : checkTreeNode 12 85 9 [2,0,0,6,0,1,0,0,5,4,3] [8] [] t42919 = true := by
  decide +kernel
def t42918 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t42918_ok : checkTreeNode 12 85 9 [2,0,0,6,0,1,0,5,8,4,3] [] [] t42918 = true := by
  decide +kernel
def t42917 : CertTree := (.dual 25 [(2,p 0xb96940b49c5a4c4482907922082),(1,p 0x12948729438e1082),(2,p 0x38a1082)] [])
theorem t42917_ok : checkTreeNode 12 85 9 [2,0,0,6,0,1,8,5,0,4,3] [] [] t42917 = true := by
  decide +kernel
def t42916 : CertTree := (.dual 10000 [(161,p 0xb9694172ce614728839079a3082),(807,p 0x5cb4a089073083946921882),(484,p 0x5cb4a0890730739448e1882),(322,p 0xe1084)] [])
theorem t42916_ok : checkTreeNode 12 85 9 [2,0,0,6,8,1,0,5,0,4,3] [] [] t42916 = true := by
  decide +kernel
def t42915 : CertTree := (.dual 9996 [(333,p 0xb9694172ce62241481ca31a3082),(1000,p 0x5cb4a0890730f18a4122082)] [])
theorem t42915_ok : checkTreeNode 12 85 9 [2,0,8,6,0,1,0,5,0,4,3] [] [] t42915 = true := by
  decide +kernel
def t42914 : CertTree := (.branch false t78807 [(2,t78808),(4,t78809),(6,t78810),(8,t78811)])
theorem t42914_ok : checkTreeNode 12 85 9 [2,8,0,6,0,1,0,5,0,4,3] [] [] t42914 = true := by
  dsimp only [t42914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78807_ok,t78808_ok,t78809_ok,t78810_ok,t78811_ok]
  decide +kernel
def t42913 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42913_ok : checkTreeNode 12 85 9 [2,0,0,6,0,1,0,5,0,4,3] [8] [] t42913 = true := by
  decide +kernel
def t42912 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t42912_ok : checkTreeNode 12 85 9 [2,0,6,0,0,1,0,5,8,4,3] [] [] t42912 = true := by
  decide +kernel
def t42911 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c44f1883122082),(2500,p 0xb10840a1082)] [])
theorem t42911_ok : checkTreeNode 12 85 9 [2,0,6,0,0,1,8,5,0,4,3] [] [] t42911 = true := by
  decide +kernel
def t42910 : CertTree := (.dual 10002 [(196,p 0xb9694172ce61672911c831a3082),(588,p 0xb96941120e610728d1883122082),(589,p 0xb96941120e60e728d10830e1882),(2156,p 0x1084)] [])
theorem t42910_ok : checkTreeNode 12 85 9 [2,0,6,0,8,1,0,5,0,4,3] [] [] t42910 = true := by
  decide +kernel
def t42909 : CertTree := (.branch false t78802 [(1,t78803),(4,t78804),(6,t78805),(8,t78806)])
theorem t42909_ok : checkTreeNode 12 85 9 [2,0,6,8,0,1,0,5,0,4,3] [] [] t42909 = true := by
  dsimp only [t42909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78802_ok,t78803_ok,t78804_ok,t78805_ok,t78806_ok]
  decide +kernel
def t42908 : CertTree := (.branch false t78797 [(3,t78798),(4,t78799),(6,t78800),(8,t78801)])
theorem t42908_ok : checkTreeNode 12 85 9 [2,8,6,0,0,1,0,5,0,4,3] [] [] t42908 = true := by
  dsimp only [t42908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78797_ok,t78798_ok,t78799_ok,t78800_ok,t78801_ok]
  decide +kernel
def t42907 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t42907_ok : checkTreeNode 12 85 9 [2,0,6,0,0,1,0,5,0,4,3] [8] [] t42907 = true := by
  decide +kernel
def t42906 : CertTree := (.branch false t78791 [(2,t78792),(3,t78793),(4,t78794),(6,t78795),(8,t78796)])
theorem t42906_ok : checkTreeNode 12 85 9 [2,6,0,0,0,1,0,5,0,4,3] [] [] t42906 = true := by
  dsimp only [t42906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78791_ok,t78792_ok,t78793_ok,t78794_ok,t78795_ok,t78796_ok]
  decide +kernel
def t21571 : CertTree := (.branch false t42919 [(1,t42920),(2,t42921),(4,t42922),(6,t42923),(7,t42924)])
theorem t21571_ok : checkTreeNode 12 85 8 [2,0,0,6,0,1,0,0,5,4,3] [] [] t21571 = true := by
  dsimp only [t21571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42919_ok,t42920_ok,t42921_ok,t42922_ok,t42923_ok,t42924_ok]
  decide +kernel
def t21570 : CertTree := (.branch false t42913 [(1,t42914),(2,t42915),(4,t42916),(6,t42917),(8,t42918)])
theorem t21570_ok : checkTreeNode 12 85 8 [2,0,0,6,0,1,0,5,0,4,3] [] [] t21570 = true := by
  dsimp only [t21570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42913_ok,t42914_ok,t42915_ok,t42916_ok,t42917_ok,t42918_ok]
  decide +kernel
def t21569 : CertTree := (.branch false t42907 [(1,t42908),(3,t42909),(4,t42910),(6,t42911),(8,t42912)])
theorem t21569_ok : checkTreeNode 12 85 8 [2,0,6,0,0,1,0,5,0,4,3] [] [] t21569 = true := by
  dsimp only [t21569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42907_ok,t42908_ok,t42909_ok,t42910_ok,t42911_ok,t42912_ok]
  decide +kernel
def t21568 : CertTree := (.advance 0 2 t42906)
theorem t21568_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,0,5,0,4,3] [] [] t21568 = true := by
  dsimp only [t21568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42906_ok]
  decide +kernel
def t10435 : CertTree := (.dual 9998 [(172,p 0x5cb398ba669a3082),(173,p 0x4c839879a5922082),(862,p 0x44839879a4922082),(517,p 0x44739869638e1882)] [])
theorem t10435_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,6,5,4,3] [] [] t10435 = true := by
  decide +kernel
def t10434 : CertTree := (.conflictDup 5 7 9 11)
theorem t10434_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,6,0,5,4,3] [] [] t10434 = true := by
  decide +kernel
def t10433 : CertTree := (.conflictDup 4 6 9 11)
theorem t10433_ok : checkTreeNode 12 85 7 [2,0,0,0,6,1,0,0,5,4,3] [] [] t10433 = true := by
  decide +kernel
def t10432 : CertTree := (.advance 9 11 t21571)
theorem t10432_ok : checkTreeNode 12 85 7 [2,0,0,6,0,1,0,0,5,4,3] [] [] t10432 = true := by
  dsimp only [t10432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21571_ok]
  decide +kernel
def t10431 : CertTree := (.dual 10000 [(357,p 0xbae59cc4cf1c831a3082),(357,p 0xba649cc3cd1883122082),(1072,p 0x99e39cc34910830e1882)] [])
theorem t10431_ok : checkTreeNode 12 85 7 [2,0,6,0,0,1,0,0,5,4,3] [] [] t10431 = true := by
  decide +kernel
def t10430 : CertTree := (.dual 2 [(1,p 0x4cf1ce61a48e18c4),(1,p 0x2108)] [])
theorem t10430_ok : checkTreeNode 12 85 7 [2,6,0,0,0,1,0,0,5,4,3] [] [] t10430 = true := by
  decide +kernel
def t10429 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t10429_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,0,5,4,3] [6] [] t10429 = true := by
  decide +kernel
def t10428 : CertTree := (.dual 9998 [(172,p 0x5cb398ba669a3082),(173,p 0x4c839879a5922082),(862,p 0x44839879a4922082),(517,p 0x44739869638e1882)] [])
theorem t10428_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,5,6,4,3] [] [] t10428 = true := by
  decide +kernel
def t10427 : CertTree := (.conflictDup 5 7 9 11)
theorem t10427_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,6,5,0,4,3] [] [] t10427 = true := by
  decide +kernel
def t10426 : CertTree := (.conflictDup 4 6 9 11)
theorem t10426_ok : checkTreeNode 12 85 7 [2,0,0,0,6,1,0,5,0,4,3] [] [] t10426 = true := by
  decide +kernel
def t10425 : CertTree := (.advance 9 11 t21570)
theorem t10425_ok : checkTreeNode 12 85 7 [2,0,0,6,0,1,0,5,0,4,3] [] [] t10425 = true := by
  dsimp only [t10425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21570_ok]
  decide +kernel
def t10424 : CertTree := (.advance 9 11 t21569)
theorem t10424_ok : checkTreeNode 12 85 7 [2,0,6,0,0,1,0,5,0,4,3] [] [] t10424 = true := by
  dsimp only [t10424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21569_ok]
  decide +kernel
def t10423 : CertTree := (.advance 9 11 t21568)
theorem t10423_ok : checkTreeNode 12 85 7 [2,6,0,0,0,1,0,5,0,4,3] [] [] t10423 = true := by
  dsimp only [t10423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21568_ok]
  decide +kernel
def t10422 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t10422_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,5,0,4,3] [6] [] t10422 = true := by
  decide +kernel
def t4270 : CertTree := (.dual 10003 [(526,p 0x5d75d5448314398834518828c2),(527,p 0x5d75d344731439882c518828c2),(1579,p 0xba689e318c),(526,p 0x4a52)] [])
theorem t4270_ok : checkTreeNode 12 85 7 [1,2,0,4,6,0,0,0,0,0,5] [] [] t4270 = true := by
  decide +kernel
def t4269 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t4269_ok : checkTreeNode 12 85 7 [1,2,6,4,0,0,0,0,0,0,5] [] [] t4269 = true := by
  decide +kernel
def t4268 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t4268_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,0,0,0,0,5] [6] [] t4268 = true := by
  decide +kernel
def t4242 : CertTree := (.branch false t10429 [(1,t10430),(2,t10431),(3,t10432),(4,t10433),(6,t10434),(7,t10435)])
theorem t4242_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,0,5,4,3] [] [] t4242 = true := by
  dsimp only [t4242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10429_ok,t10430_ok,t10431_ok,t10432_ok,t10433_ok,t10434_ok,t10435_ok]
  decide +kernel
def t4241 : CertTree := (.branch false t10422 [(1,t10423),(2,t10424),(3,t10425),(4,t10426),(6,t10427),(8,t10428)])
theorem t4241_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,5,0,4,3] [] [] t4241 = true := by
  dsimp only [t4241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10422_ok,t10423_ok,t10424_ok,t10425_ok,t10426_ok,t10427_ok,t10428_ok]
  decide +kernel
end Pure12L85
