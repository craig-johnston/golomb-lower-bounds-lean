import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208478 : CertTree := (.conflictDup 1 4 7 9)
theorem t208478_ok : checkTreeNode 12 85 16 [1,11,9,5,0,2,6,15,10,3,4] [] [] t208478 = true := by
  decide +kernel
def t208477 : CertTree := (.conflictDup 4 6 8 11)
theorem t208477_ok : checkTreeNode 12 85 16 [1,11,9,5,15,2,6,0,10,3,4] [] [] t208477 = true := by
  decide +kernel
def t208476 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208476_ok : checkTreeNode 12 85 16 [1,11,9,5,0,2,6,0,10,3,4] [15] [] t208476 = true := by
  decide +kernel
def t202399 : CertTree := (.conflictDup 1 3 7 9)
theorem t202399_ok : checkTreeNode 12 85 15 [1,10,13,5,0,2,6,14,9,3,4] [] [] t202399 = true := by
  decide +kernel
def t202398 : CertTree := (.conflictDup 4 6 8 11)
theorem t202398_ok : checkTreeNode 12 85 15 [1,10,13,5,14,2,6,0,9,3,4] [] [] t202398 = true := by
  decide +kernel
def t202397 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202397_ok : checkTreeNode 12 85 15 [1,10,13,5,0,2,6,0,9,3,4] [14] [] t202397 = true := by
  decide +kernel
def t202396 : CertTree := (.branch false t208476 [(4,t208477),(7,t208478)])
theorem t202396_ok : checkTreeNode 12 85 15 [1,11,9,5,0,2,6,0,10,3,4] [] [] t202396 = true := by
  dsimp only [t202396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208476_ok,t208477_ok,t208478_ok]
  decide +kernel
def t188598 : CertTree := (.conflictDup 1 3 7 10)
theorem t188598_ok : checkTreeNode 12 85 14 [1,9,12,11,6,2,0,5,13,3,4] [] [] t188598 = true := by
  decide +kernel
def t188597 : CertTree := (.conflictDup 1 3 4 7)
theorem t188597_ok : checkTreeNode 12 85 14 [1,9,12,11,6,2,13,5,0,3,4] [] [] t188597 = true := by
  decide +kernel
def t188596 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188596_ok : checkTreeNode 12 85 14 [1,9,12,11,6,2,0,5,0,3,4] [13] [] t188596 = true := by
  decide +kernel
def t188595 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t188595_ok : checkTreeNode 12 85 14 [1,10,0,5,0,2,6,13,9,3,4] [] [] t188595 = true := by
  decide +kernel
def t188594 : CertTree := (.dual 10004 [(667,p 0x172d0716830841442083c618830c2),(666,p 0x842020c6)] [])
theorem t188594_ok : checkTreeNode 12 85 14 [1,10,0,5,13,2,6,0,9,3,4] [] [] t188594 = true := by
  decide +kernel
def t188593 : CertTree := (.branch false t202397 [(4,t202398),(7,t202399)])
theorem t188593_ok : checkTreeNode 12 85 14 [1,10,13,5,0,2,6,0,9,3,4] [] [] t188593 = true := by
  dsimp only [t188593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202397_ok,t202398_ok,t202399_ok]
  decide +kernel
def t188592 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188592_ok : checkTreeNode 12 85 14 [1,10,0,5,0,2,6,0,9,3,4] [13] [] t188592 = true := by
  decide +kernel
def t188591 : CertTree := (.advance 2 4 t202396)
theorem t188591_ok : checkTreeNode 12 85 14 [1,11,9,5,0,2,6,0,10,3,4] [] [] t188591 = true := by
  dsimp only [t188591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202396_ok]
  decide +kernel
def t188590 : CertTree := (.conflictDup 0 4 7 10)
theorem t188590_ok : checkTreeNode 12 85 14 [1,9,12,5,0,2,6,13,11,3,4] [] [] t188590 = true := by
  decide +kernel
def t188589 : CertTree := (.conflictDup 3 5 8 11)
theorem t188589_ok : checkTreeNode 12 85 14 [1,9,12,5,13,2,6,0,11,3,4] [] [] t188589 = true := by
  decide +kernel
def t188588 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188588_ok : checkTreeNode 12 85 14 [1,9,12,5,0,2,6,0,11,3,4] [13] [] t188588 = true := by
  decide +kernel
def t188587 : CertTree := (.conflictDup 6 8 8 11)
theorem t188587_ok : checkTreeNode 12 85 14 [1,9,11,5,0,2,6,13,12,3,4] [] [] t188587 = true := by
  decide +kernel
def t188586 : CertTree := (.conflictDup 4 6 8 10)
theorem t188586_ok : checkTreeNode 12 85 14 [1,9,11,5,13,2,6,0,12,3,4] [] [] t188586 = true := by
  decide +kernel
def t188585 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188585_ok : checkTreeNode 12 85 14 [1,9,11,5,0,2,6,0,12,3,4] [13] [] t188585 = true := by
  decide +kernel
def t161701 : CertTree := (.conflictDup 3 6 8 11)
theorem t161701_ok : checkTreeNode 12 85 13 [1,9,0,11,6,2,0,5,12,3,4] [] [] t161701 = true := by
  decide +kernel
def t161700 : CertTree := (.conflictDup 3 5 6 8)
theorem t161700_ok : checkTreeNode 12 85 13 [1,9,0,11,6,2,12,5,0,3,4] [] [] t161700 = true := by
  decide +kernel
def t161699 : CertTree := (.branch false t188596 [(6,t188597),(8,t188598)])
theorem t161699_ok : checkTreeNode 12 85 13 [1,9,12,11,6,2,0,5,0,3,4] [] [] t161699 = true := by
  dsimp only [t161699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188596_ok,t188597_ok,t188598_ok]
  decide +kernel
def t161698 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161698_ok : checkTreeNode 12 85 13 [1,9,0,11,6,2,0,5,0,3,4] [12] [] t161698 = true := by
  decide +kernel
def t161697 : CertTree := (.conflictDup 1 3 7 10)
theorem t161697_ok : checkTreeNode 12 85 13 [1,9,11,0,6,2,0,5,12,3,4] [] [] t161697 = true := by
  decide +kernel
def t161696 : CertTree := (.conflictDup 1 3 4 7)
theorem t161696_ok : checkTreeNode 12 85 13 [1,9,11,0,6,2,12,5,0,3,4] [] [] t161696 = true := by
  decide +kernel
def t161695 : CertTree := (.conflictDup 1 3 3 6)
theorem t161695_ok : checkTreeNode 12 85 13 [1,9,11,12,6,2,0,5,0,3,4] [] [] t161695 = true := by
  decide +kernel
def t161694 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161694_ok : checkTreeNode 12 85 13 [1,9,11,0,6,2,0,5,0,3,4] [12] [] t161694 = true := by
  decide +kernel
def t161693 : CertTree := (.branch false t188592 [(2,t188593),(4,t188594),(7,t188595)])
theorem t161693_ok : checkTreeNode 12 85 13 [1,10,0,5,0,2,6,0,9,3,4] [] [] t161693 = true := by
  dsimp only [t161693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188592_ok,t188593_ok,t188594_ok,t188595_ok]
  decide +kernel
def t161692 : CertTree := (.advance 8 10 t188591)
theorem t161692_ok : checkTreeNode 12 85 13 [1,11,9,5,0,2,6,0,10,3,4] [] [] t161692 = true := by
  dsimp only [t161692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188591_ok]
  decide +kernel
def t161691 : CertTree := (.conflictDup 1 3 8 11)
theorem t161691_ok : checkTreeNode 12 85 13 [1,10,9,5,0,2,6,0,12,3,4] [] [] t161691 = true := by
  decide +kernel
def t161690 : CertTree := (.conflictDup 0 3 5 8)
theorem t161690_ok : checkTreeNode 12 85 13 [1,10,9,5,0,2,6,12,0,3,4] [] [] t161690 = true := by
  decide +kernel
def t161689 : CertTree := (.conflictDup 0 3 4 7)
theorem t161689_ok : checkTreeNode 12 85 13 [1,10,9,5,12,2,6,0,0,3,4] [] [] t161689 = true := by
  decide +kernel
def t161688 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t161688_ok : checkTreeNode 12 85 13 [1,10,9,5,0,2,6,0,0,3,4] [12] [] t161688 = true := by
  decide +kernel
def t161687 : CertTree := (.conflictDup 6 8 8 11)
theorem t161687_ok : checkTreeNode 12 85 13 [1,9,0,5,0,2,6,12,11,3,4] [] [] t161687 = true := by
  decide +kernel
def t161686 : CertTree := (.conflictDup 4 6 8 10)
theorem t161686_ok : checkTreeNode 12 85 13 [1,9,0,5,12,2,6,0,11,3,4] [] [] t161686 = true := by
  decide +kernel
def t161685 : CertTree := (.branch false t188588 [(4,t188589),(7,t188590)])
theorem t161685_ok : checkTreeNode 12 85 13 [1,9,12,5,0,2,6,0,11,3,4] [] [] t161685 = true := by
  dsimp only [t161685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188588_ok,t188589_ok,t188590_ok]
  decide +kernel
def t161684 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161684_ok : checkTreeNode 12 85 13 [1,9,0,5,0,2,6,0,11,3,4] [12] [] t161684 = true := by
  decide +kernel
def t161683 : CertTree := (.branch false t188585 [(4,t188586),(7,t188587)])
theorem t161683_ok : checkTreeNode 12 85 13 [1,9,11,5,0,2,6,0,12,3,4] [] [] t161683 = true := by
  dsimp only [t161683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188585_ok,t188586_ok,t188587_ok]
  decide +kernel
def t161682 : CertTree := (.conflictDup 1 3 5 8)
theorem t161682_ok : checkTreeNode 12 85 13 [1,9,11,5,0,2,6,12,0,3,4] [] [] t161682 = true := by
  decide +kernel
def t161681 : CertTree := (.conflictDup 1 3 4 7)
theorem t161681_ok : checkTreeNode 12 85 13 [1,9,11,5,12,2,6,0,0,3,4] [] [] t161681 = true := by
  decide +kernel
def t161680 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t161680_ok : checkTreeNode 12 85 13 [1,9,11,5,0,2,6,0,0,3,4] [12] [] t161680 = true := by
  decide +kernel
def t123564 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2)] [])
theorem t123564_ok : checkTreeNode 12 85 12 [1,9,0,0,6,2,0,5,11,3,4] [] [] t123564 = true := by
  decide +kernel
def t123563 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t123563_ok : checkTreeNode 12 85 12 [1,9,0,0,6,2,11,5,0,3,4] [] [] t123563 = true := by
  decide +kernel
def t123562 : CertTree := (.branch false t161698 [(2,t161699),(6,t161700),(8,t161701)])
theorem t123562_ok : checkTreeNode 12 85 12 [1,9,0,11,6,2,0,5,0,3,4] [] [] t123562 = true := by
  dsimp only [t123562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161698_ok,t161699_ok,t161700_ok,t161701_ok]
  decide +kernel
def t123561 : CertTree := (.branch false t161694 [(3,t161695),(6,t161696),(8,t161697)])
theorem t123561_ok : checkTreeNode 12 85 12 [1,9,11,0,6,2,0,5,0,3,4] [] [] t123561 = true := by
  dsimp only [t123561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161694_ok,t161695_ok,t161696_ok,t161697_ok]
  decide +kernel
def t123560 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123560_ok : checkTreeNode 12 85 12 [1,9,0,0,6,2,0,5,0,3,4] [11] [] t123560 = true := by
  decide +kernel
def t123559 : CertTree := (.conflictDup 0 3 8 11)
theorem t123559_ok : checkTreeNode 12 85 12 [1,9,8,6,0,2,0,5,11,3,4] [] [] t123559 = true := by
  decide +kernel
def t123558 : CertTree := (.conflictDup 0 3 5 8)
theorem t123558_ok : checkTreeNode 12 85 12 [1,9,8,6,0,2,11,5,0,3,4] [] [] t123558 = true := by
  decide +kernel
def t123557 : CertTree := (.conflictDup 1 3 3 5)
theorem t123557_ok : checkTreeNode 12 85 12 [1,9,8,6,11,2,0,5,0,3,4] [] [] t123557 = true := by
  decide +kernel
def t123556 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123556_ok : checkTreeNode 12 85 12 [1,9,8,6,0,2,0,5,0,3,4] [11] [] t123556 = true := by
  decide +kernel
def t123555 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t123555_ok : checkTreeNode 12 85 12 [1,8,0,6,0,2,10,5,11,3,4] [] [] t123555 = true := by
  decide +kernel
def t123554 : CertTree := (.conflictDup 3 5 5 8)
theorem t123554_ok : checkTreeNode 12 85 12 [1,8,0,6,11,2,10,5,0,3,4] [] [] t123554 = true := by
  decide +kernel
def t123553 : CertTree := (.conflictDup 2 4 5 8)
theorem t123553_ok : checkTreeNode 12 85 12 [1,8,11,6,0,2,10,5,0,3,4] [] [] t123553 = true := by
  decide +kernel
def t123552 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123552_ok : checkTreeNode 12 85 12 [1,8,0,6,0,2,10,5,0,3,4] [11] [] t123552 = true := by
  decide +kernel
def t123551 : CertTree := (.conflictDup 3 6 8 11)
theorem t123551_ok : checkTreeNode 12 85 12 [1,8,0,6,10,2,0,5,11,3,4] [] [] t123551 = true := by
  decide +kernel
def t123550 : CertTree := (.conflictDup 3 5 6 8)
theorem t123550_ok : checkTreeNode 12 85 12 [1,8,0,6,10,2,11,5,0,3,4] [] [] t123550 = true := by
  decide +kernel
def t123549 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123549_ok : checkTreeNode 12 85 12 [1,8,11,6,10,2,0,5,0,3,4] [] [] t123549 = true := by
  decide +kernel
def t123548 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123548_ok : checkTreeNode 12 85 12 [1,8,0,6,10,2,0,5,0,3,4] [11] [] t123548 = true := by
  decide +kernel
def t123547 : CertTree := (.conflictDup 1 3 8 11)
theorem t123547_ok : checkTreeNode 12 85 12 [1,8,10,6,0,2,0,5,11,3,4] [] [] t123547 = true := by
  decide +kernel
def t123546 : CertTree := (.conflictDup 2 4 6 8)
theorem t123546_ok : checkTreeNode 12 85 12 [1,8,10,6,0,2,11,5,0,3,4] [] [] t123546 = true := by
  decide +kernel
def t123545 : CertTree := (.conflictDup 0 3 3 6)
theorem t123545_ok : checkTreeNode 12 85 12 [1,8,10,6,11,2,0,5,0,3,4] [] [] t123545 = true := by
  decide +kernel
def t123544 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123544_ok : checkTreeNode 12 85 12 [1,8,10,6,0,2,0,5,0,3,4] [11] [] t123544 = true := by
  decide +kernel
def t123543 : CertTree := (.conflictDup 2 4 8 10)
theorem t123543_ok : checkTreeNode 12 85 12 [1,9,6,8,0,2,0,5,11,3,4] [] [] t123543 = true := by
  decide +kernel
def t123542 : CertTree := (.conflictDup 0 3 6 8)
theorem t123542_ok : checkTreeNode 12 85 12 [1,9,6,8,0,2,11,5,0,3,4] [] [] t123542 = true := by
  decide +kernel
def t123541 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123541_ok : checkTreeNode 12 85 12 [1,9,6,8,11,2,0,5,0,3,4] [] [] t123541 = true := by
  decide +kernel
def t123540 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123540_ok : checkTreeNode 12 85 12 [1,9,6,8,0,2,0,5,0,3,4] [11] [] t123540 = true := by
  decide +kernel
def t123539 : CertTree := (.conflictDup 1 3 8 10)
theorem t123539_ok : checkTreeNode 12 85 12 [1,8,6,0,10,2,0,5,11,3,4] [] [] t123539 = true := by
  decide +kernel
def t123538 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t123538_ok : checkTreeNode 12 85 12 [1,8,6,0,10,2,11,5,0,3,4] [] [] t123538 = true := by
  decide +kernel
def t123537 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123537_ok : checkTreeNode 12 85 12 [1,8,6,11,10,2,0,5,0,3,4] [] [] t123537 = true := by
  decide +kernel
def t123536 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123536_ok : checkTreeNode 12 85 12 [1,8,6,0,10,2,0,5,0,3,4] [11] [] t123536 = true := by
  decide +kernel
def t123535 : CertTree := (.conflictDup 1 3 8 10)
theorem t123535_ok : checkTreeNode 12 85 12 [1,8,6,10,0,2,0,5,11,3,4] [] [] t123535 = true := by
  decide +kernel
def t123534 : CertTree := (.conflictDup 2 4 6 8)
theorem t123534_ok : checkTreeNode 12 85 12 [1,8,6,10,0,2,11,5,0,3,4] [] [] t123534 = true := by
  decide +kernel
def t123533 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123533_ok : checkTreeNode 12 85 12 [1,8,6,10,11,2,0,5,0,3,4] [] [] t123533 = true := by
  decide +kernel
def t123532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123532_ok : checkTreeNode 12 85 12 [1,8,6,10,0,2,0,5,0,3,4] [11] [] t123532 = true := by
  decide +kernel
def t123531 : CertTree := (.conflictDup 5 8 8 11)
theorem t123531_ok : checkTreeNode 12 85 12 [1,8,0,5,0,2,10,6,11,3,4] [] [] t123531 = true := by
  decide +kernel
def t123530 : CertTree := (.conflictDup 3 5 6 8)
theorem t123530_ok : checkTreeNode 12 85 12 [1,8,0,5,11,2,10,6,0,3,4] [] [] t123530 = true := by
  decide +kernel
def t123529 : CertTree := (.conflictDup 2 4 6 8)
theorem t123529_ok : checkTreeNode 12 85 12 [1,8,11,5,0,2,10,6,0,3,4] [] [] t123529 = true := by
  decide +kernel
def t123528 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123528_ok : checkTreeNode 12 85 12 [1,8,0,5,0,2,10,6,0,3,4] [11] [] t123528 = true := by
  decide +kernel
def t123527 : CertTree := (.conflictDup 3 6 7 9)
theorem t123527_ok : checkTreeNode 12 85 12 [1,8,0,5,10,2,0,6,11,3,4] [] [] t123527 = true := by
  decide +kernel
def t123526 : CertTree := (.conflictDup 3 6 6 8)
theorem t123526_ok : checkTreeNode 12 85 12 [1,8,0,5,10,2,11,6,0,3,4] [] [] t123526 = true := by
  decide +kernel
def t123525 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123525_ok : checkTreeNode 12 85 12 [1,8,11,5,10,2,0,6,0,3,4] [] [] t123525 = true := by
  decide +kernel
def t123524 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123524_ok : checkTreeNode 12 85 12 [1,8,0,5,10,2,0,6,0,3,4] [11] [] t123524 = true := by
  decide +kernel
def t123523 : CertTree := (.conflictDup 1 3 8 11)
theorem t123523_ok : checkTreeNode 12 85 12 [1,8,10,5,0,2,0,6,11,3,4] [] [] t123523 = true := by
  decide +kernel
def t123522 : CertTree := (.conflictDup 0 3 5 8)
theorem t123522_ok : checkTreeNode 12 85 12 [1,8,10,5,0,2,11,6,0,3,4] [] [] t123522 = true := by
  decide +kernel
def t123521 : CertTree := (.conflictDup 1 3 3 6)
theorem t123521_ok : checkTreeNode 12 85 12 [1,8,10,5,11,2,0,6,0,3,4] [] [] t123521 = true := by
  decide +kernel
def t123520 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123520_ok : checkTreeNode 12 85 12 [1,8,10,5,0,2,0,6,0,3,4] [11] [] t123520 = true := by
  decide +kernel
def t123519 : CertTree := (.advance 8 10 t161693)
theorem t123519_ok : checkTreeNode 12 85 12 [1,10,0,5,0,2,6,0,9,3,4] [] [] t123519 = true := by
  dsimp only [t123519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161693_ok]
  decide +kernel
def t123518 : CertTree := (.conflictDup 6 8 8 11)
theorem t123518_ok : checkTreeNode 12 85 12 [1,0,9,5,0,2,6,11,10,3,4] [] [] t123518 = true := by
  decide +kernel
def t123517 : CertTree := (.conflictDup 4 6 8 10)
theorem t123517_ok : checkTreeNode 12 85 12 [1,0,9,5,11,2,6,0,10,3,4] [] [] t123517 = true := by
  decide +kernel
def t123516 : CertTree := (.advance 0 2 t161692)
theorem t123516_ok : checkTreeNode 12 85 12 [1,11,9,5,0,2,6,0,10,3,4] [] [] t123516 = true := by
  dsimp only [t123516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161692_ok]
  decide +kernel
def t123515 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t123515_ok : checkTreeNode 12 85 12 [1,0,9,5,0,2,6,0,10,3,4] [11] [] t123515 = true := by
  decide +kernel
def t123514 : CertTree := (.branch false t161688 [(4,t161689),(7,t161690),(8,t161691)])
theorem t123514_ok : checkTreeNode 12 85 12 [1,10,9,5,0,2,6,0,0,3,4] [] [] t123514 = true := by
  dsimp only [t123514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161688_ok,t161689_ok,t161690_ok,t161691_ok]
  decide +kernel
def t123513 : CertTree := (.branch false t161684 [(2,t161685),(4,t161686),(7,t161687)])
theorem t123513_ok : checkTreeNode 12 85 12 [1,9,0,5,0,2,6,0,11,3,4] [] [] t123513 = true := by
  dsimp only [t123513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161684_ok,t161685_ok,t161686_ok,t161687_ok]
  decide +kernel
def t123512 : CertTree := (.dual 9996 [(333,p 0x5cb4a05a4e2d262241483c618830c2),(500,p 0x5cb4a05a4e2d2622414834418820c2),(1667,p 0x18c6)] [])
theorem t123512_ok : checkTreeNode 12 85 12 [1,9,0,5,0,2,6,11,0,3,4] [] [] t123512 = true := by
  decide +kernel
def t123511 : CertTree := (.dual 50 [(3,p 0x5d72d0716830841442083c618828c2),(2,p 0x174c841c420c2c418820c2),(6,p 0x4a52)] [])
theorem t123511_ok : checkTreeNode 12 85 12 [1,9,0,5,11,2,6,0,0,3,4] [] [] t123511 = true := by
  decide +kernel
def t123510 : CertTree := (.branch false t161680 [(4,t161681),(7,t161682),(8,t161683)])
theorem t123510_ok : checkTreeNode 12 85 12 [1,9,11,5,0,2,6,0,0,3,4] [] [] t123510 = true := by
  dsimp only [t123510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161680_ok,t161681_ok,t161682_ok,t161683_ok]
  decide +kernel
def t123509 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123509_ok : checkTreeNode 12 85 12 [1,9,0,5,0,2,6,0,0,3,4] [11] [] t123509 = true := by
  decide +kernel
def t86506 : CertTree := (.branch false t123560 [(2,t123561),(3,t123562),(6,t123563),(8,t123564)])
theorem t86506_ok : checkTreeNode 12 85 11 [1,9,0,0,6,2,0,5,0,3,4] [] [] t86506 = true := by
  dsimp only [t86506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123560_ok,t123561_ok,t123562_ok,t123563_ok,t123564_ok]
  decide +kernel
def t86505 : CertTree := (.branch false t123556 [(4,t123557),(6,t123558),(8,t123559)])
theorem t86505_ok : checkTreeNode 12 85 11 [1,9,8,6,0,2,0,5,0,3,4] [] [] t86505 = true := by
  dsimp only [t86505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123556_ok,t123557_ok,t123558_ok,t123559_ok]
  decide +kernel
def t86504 : CertTree := (.dual 8 [(1,p 0x1120e61a314824418820c2),(1,p 0x2241cc34629020c6)] [])
theorem t86504_ok : checkTreeNode 12 85 11 [1,8,0,6,0,2,0,5,10,3,4] [] [] t86504 = true := by
  decide +kernel
def t86503 : CertTree := (.branch false t123552 [(2,t123553),(4,t123554),(8,t123555)])
theorem t86503_ok : checkTreeNode 12 85 11 [1,8,0,6,0,2,10,5,0,3,4] [] [] t86503 = true := by
  dsimp only [t86503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123552_ok,t123553_ok,t123554_ok,t123555_ok]
  decide +kernel
def t86502 : CertTree := (.branch false t123548 [(2,t123549),(6,t123550),(8,t123551)])
theorem t86502_ok : checkTreeNode 12 85 11 [1,8,0,6,10,2,0,5,0,3,4] [] [] t86502 = true := by
  dsimp only [t86502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123548_ok,t123549_ok,t123550_ok,t123551_ok]
  decide +kernel
def t86501 : CertTree := (.branch false t123544 [(4,t123545),(6,t123546),(8,t123547)])
theorem t86501_ok : checkTreeNode 12 85 11 [1,8,10,6,0,2,0,5,0,3,4] [] [] t86501 = true := by
  dsimp only [t86501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123544_ok,t123545_ok,t123546_ok,t123547_ok]
  decide +kernel
def t86500 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86500_ok : checkTreeNode 12 85 11 [1,8,0,6,0,2,0,5,0,3,4] [10] [] t86500 = true := by
  decide +kernel
def t86499 : CertTree := (.branch false t123540 [(4,t123541),(6,t123542),(8,t123543)])
theorem t86499_ok : checkTreeNode 12 85 11 [1,9,6,8,0,2,0,5,0,3,4] [] [] t86499 = true := by
  dsimp only [t86499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123540_ok,t123541_ok,t123542_ok,t123543_ok]
  decide +kernel
def t86498 : CertTree := (.conflictDup 0 3 7 9)
theorem t86498_ok : checkTreeNode 12 85 11 [1,8,6,0,0,2,0,5,10,3,4] [] [] t86498 = true := by
  decide +kernel
def t86497 : CertTree := (.conflictDup 0 3 6 8)
theorem t86497_ok : checkTreeNode 12 85 11 [1,8,6,0,0,2,10,5,0,3,4] [] [] t86497 = true := by
  decide +kernel
def t86496 : CertTree := (.branch false t123536 [(3,t123537),(6,t123538),(8,t123539)])
theorem t86496_ok : checkTreeNode 12 85 11 [1,8,6,0,10,2,0,5,0,3,4] [] [] t86496 = true := by
  dsimp only [t86496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123536_ok,t123537_ok,t123538_ok,t123539_ok]
  decide +kernel
def t86495 : CertTree := (.branch false t123532 [(4,t123533),(6,t123534),(8,t123535)])
theorem t86495_ok : checkTreeNode 12 85 11 [1,8,6,10,0,2,0,5,0,3,4] [] [] t86495 = true := by
  dsimp only [t86495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123532_ok,t123533_ok,t123534_ok,t123535_ok]
  decide +kernel
def t86494 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86494_ok : checkTreeNode 12 85 11 [1,8,6,0,0,2,0,5,0,3,4] [10] [] t86494 = true := by
  decide +kernel
def t86493 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t86493_ok : checkTreeNode 12 85 11 [1,8,0,5,0,2,0,6,10,3,4] [] [] t86493 = true := by
  decide +kernel
def t86492 : CertTree := (.branch false t123528 [(2,t123529),(4,t123530),(8,t123531)])
theorem t86492_ok : checkTreeNode 12 85 11 [1,8,0,5,0,2,10,6,0,3,4] [] [] t86492 = true := by
  dsimp only [t86492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123528_ok,t123529_ok,t123530_ok,t123531_ok]
  decide +kernel
def t86491 : CertTree := (.branch false t123524 [(2,t123525),(6,t123526),(8,t123527)])
theorem t86491_ok : checkTreeNode 12 85 11 [1,8,0,5,10,2,0,6,0,3,4] [] [] t86491 = true := by
  dsimp only [t86491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123524_ok,t123525_ok,t123526_ok,t123527_ok]
  decide +kernel
def t86490 : CertTree := (.branch false t123520 [(4,t123521),(6,t123522),(8,t123523)])
theorem t86490_ok : checkTreeNode 12 85 11 [1,8,10,5,0,2,0,6,0,3,4] [] [] t86490 = true := by
  dsimp only [t86490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123520_ok,t123521_ok,t123522_ok,t123523_ok]
  decide +kernel
def t86489 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86489_ok : checkTreeNode 12 85 11 [1,8,0,5,0,2,0,6,0,3,4] [10] [] t86489 = true := by
  decide +kernel
def t86488 : CertTree := (.conflictDup 6 8 8 11)
theorem t86488_ok : checkTreeNode 12 85 11 [1,0,0,5,0,2,6,10,9,3,4] [] [] t86488 = true := by
  decide +kernel
def t86487 : CertTree := (.conflictDup 4 6 8 10)
theorem t86487_ok : checkTreeNode 12 85 11 [1,0,0,5,10,2,6,0,9,3,4] [] [] t86487 = true := by
  decide +kernel
def t86486 : CertTree := (.dual 3335 [(145,p 0x2e5a0e2d062241481ca31a3082),(145,p 0x2e520e25061e394818a3122082),(507,p 0xa1082)] [])
theorem t86486_ok : checkTreeNode 12 85 11 [1,0,10,5,0,2,6,0,9,3,4] [] [] t86486 = true := by
  decide +kernel
def t86485 : CertTree := (.advance 0 2 t123519)
theorem t86485_ok : checkTreeNode 12 85 11 [1,10,0,5,0,2,6,0,9,3,4] [] [] t86485 = true := by
  dsimp only [t86485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123519_ok]
  decide +kernel
def t86484 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t86484_ok : checkTreeNode 12 85 11 [1,0,0,5,0,2,6,0,9,3,4] [10] [] t86484 = true := by
  decide +kernel
def t86483 : CertTree := (.branch false t123515 [(1,t123516),(4,t123517),(7,t123518)])
theorem t86483_ok : checkTreeNode 12 85 11 [1,0,9,5,0,2,6,0,10,3,4] [] [] t86483 = true := by
  dsimp only [t86483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123515_ok,t123516_ok,t123517_ok,t123518_ok]
  decide +kernel
def t86482 : CertTree := (.dual 9998 [(357,p 0x5cb4a05a4e2d2622414820a31a3082),(476,p 0x5cb4a05a4e2d2622394818a3122082),(3572,p 0x1084)] [])
theorem t86482_ok : checkTreeNode 12 85 11 [1,0,9,5,0,2,6,10,0,3,4] [] [] t86482 = true := by
  decide +kernel
def t86481 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t86481_ok : checkTreeNode 12 85 11 [1,0,9,5,10,2,6,0,0,3,4] [] [] t86481 = true := by
  decide +kernel
def t86480 : CertTree := (.advance 0 2 t123514)
theorem t86480_ok : checkTreeNode 12 85 11 [1,10,9,5,0,2,6,0,0,3,4] [] [] t86480 = true := by
  dsimp only [t86480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123514_ok]
  decide +kernel
def t86479 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t86479_ok : checkTreeNode 12 85 11 [1,0,9,5,0,2,6,0,0,3,4] [10] [] t86479 = true := by
  decide +kernel
def t86478 : CertTree := (.branch false t123509 [(2,t123510),(4,t123511),(7,t123512),(8,t123513)])
theorem t86478_ok : checkTreeNode 12 85 11 [1,9,0,5,0,2,6,0,0,3,4] [] [] t86478 = true := by
  dsimp only [t86478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123509_ok,t123510_ok,t123511_ok,t123512_ok,t123513_ok]
  decide +kernel
def t50618 : CertTree := (.dual 10002 [(1667,p 0x2241cc20e51a58e1882),(833,p 0x1638a1082),(833,p 0x38a1082)] [])
theorem t50618_ok : checkTreeNode 12 85 10 [1,0,0,0,6,2,0,5,9,3,4] [] [] t50618 = true := by
  decide +kernel
def t50617 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082)] [])
theorem t50617_ok : checkTreeNode 12 85 10 [1,0,0,0,6,2,9,5,0,3,4] [] [] t50617 = true := by
  decide +kernel
def t50616 : CertTree := (.dual 10000 [(227,p 0xb9694172ce614728839069a3082),(682,p 0x5cb4a089073083946922082),(455,p 0x5cb4a0890730739448e1882)] [])
theorem t50616_ok : checkTreeNode 12 85 10 [1,0,0,9,6,2,0,5,0,3,4] [] [] t50616 = true := by
  decide +kernel
def t50615 : CertTree := (.dual 10002 [(833,p 0xb96941120e610728d1883122082),(834,p 0xb96941120e610728d10830e1882)] [])
theorem t50615_ok : checkTreeNode 12 85 10 [1,0,9,0,6,2,0,5,0,3,4] [] [] t50615 = true := by
  decide +kernel
def t50614 : CertTree := (.advance 0 2 t86506)
theorem t50614_ok : checkTreeNode 12 85 10 [1,9,0,0,6,2,0,5,0,3,4] [] [] t50614 = true := by
  dsimp only [t50614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86506_ok]
  decide +kernel
def t50613 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t50613_ok : checkTreeNode 12 85 10 [1,0,0,0,6,2,0,5,0,3,4] [9] [] t50613 = true := by
  decide +kernel
def t50612 : CertTree := (.conflictDup 2 4 7 9)
theorem t50612_ok : checkTreeNode 12 85 10 [1,0,8,6,0,2,0,5,9,3,4] [] [] t50612 = true := by
  decide +kernel
def t50611 : CertTree := (.conflictDup 2 4 6 8)
theorem t50611_ok : checkTreeNode 12 85 10 [1,0,8,6,0,2,9,5,0,3,4] [] [] t50611 = true := by
  decide +kernel
def t50610 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t50610_ok : checkTreeNode 12 85 10 [1,0,8,6,9,2,0,5,0,3,4] [] [] t50610 = true := by
  decide +kernel
def t50609 : CertTree := (.advance 0 2 t86505)
theorem t50609_ok : checkTreeNode 12 85 10 [1,9,8,6,0,2,0,5,0,3,4] [] [] t50609 = true := by
  dsimp only [t50609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86505_ok]
  decide +kernel
def t50608 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50608_ok : checkTreeNode 12 85 10 [1,0,8,6,0,2,0,5,0,3,4] [9] [] t50608 = true := by
  decide +kernel
def t50607 : CertTree := (.branch false t86500 [(2,t86501),(4,t86502),(6,t86503),(8,t86504)])
theorem t50607_ok : checkTreeNode 12 85 10 [1,8,0,6,0,2,0,5,0,3,4] [] [] t50607 = true := by
  dsimp only [t50607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86500_ok,t86501_ok,t86502_ok,t86503_ok,t86504_ok]
  decide +kernel
def t50606 : CertTree := (.dual 5000 [(64,p 0x172ce614728f1c831a3082),(577,p 0x1120e60e728d18830e1882),(64,p 0xf1ce60e728b10830e1882),(449,p 0x1e39cc10840e1882)] [])
theorem t50606_ok : checkTreeNode 12 85 10 [1,0,6,0,8,2,0,5,9,3,4] [] [] t50606 = true := by
  decide +kernel
def t50605 : CertTree := (.dual 9998 [(161,p 0x2e5a502d271693111c831a3082),(484,p 0x2e5a502d2714930f1c83122082),(1371,p 0x14948910830e1882)] [])
theorem t50605_ok : checkTreeNode 12 85 10 [1,0,6,0,8,2,9,5,0,3,4] [] [] t50605 = true := by
  decide +kernel
def t50604 : CertTree := (.dual 9998 [(333,p 0x2e5a505c939841ca1ce4162882),(667,p 0x172d282641cc1ce5122082),(333,p 0x172d282241cc1ce5122082),(667,p 0x1ce70a1082)] [])
theorem t50604_ok : checkTreeNode 12 85 10 [1,0,6,9,8,2,0,5,0,3,4] [] [] t50604 = true := by
  decide +kernel
def t50603 : CertTree := (.conflictDup 0 2 4 6)
theorem t50603_ok : checkTreeNode 12 85 10 [1,9,6,0,8,2,0,5,0,3,4] [] [] t50603 = true := by
  decide +kernel
def t50602 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50602_ok : checkTreeNode 12 85 10 [1,0,6,0,8,2,0,5,0,3,4] [9] [] t50602 = true := by
  decide +kernel
def t50601 : CertTree := (.conflictDup 2 4 7 9)
theorem t50601_ok : checkTreeNode 12 85 10 [1,0,6,8,0,2,0,5,9,3,4] [] [] t50601 = true := by
  decide +kernel
def t50600 : CertTree := (.conflictDup 2 4 6 8)
theorem t50600_ok : checkTreeNode 12 85 10 [1,0,6,8,0,2,9,5,0,3,4] [] [] t50600 = true := by
  decide +kernel
def t50599 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t50599_ok : checkTreeNode 12 85 10 [1,0,6,8,9,2,0,5,0,3,4] [] [] t50599 = true := by
  decide +kernel
def t50598 : CertTree := (.advance 0 2 t86499)
theorem t50598_ok : checkTreeNode 12 85 10 [1,9,6,8,0,2,0,5,0,3,4] [] [] t50598 = true := by
  dsimp only [t50598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86499_ok]
  decide +kernel
def t50597 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50597_ok : checkTreeNode 12 85 10 [1,0,6,8,0,2,0,5,0,3,4] [9] [] t50597 = true := by
  decide +kernel
def t50596 : CertTree := (.branch false t86494 [(3,t86495),(4,t86496),(6,t86497),(8,t86498)])
theorem t50596_ok : checkTreeNode 12 85 10 [1,8,6,0,0,2,0,5,0,3,4] [] [] t50596 = true := by
  dsimp only [t50596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86494_ok,t86495_ok,t86496_ok,t86497_ok,t86498_ok]
  decide +kernel
def t50595 : CertTree := (.branch false t86489 [(2,t86490),(4,t86491),(6,t86492),(8,t86493)])
theorem t50595_ok : checkTreeNode 12 85 10 [1,8,0,5,0,2,0,6,0,3,4] [] [] t50595 = true := by
  dsimp only [t50595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86489_ok,t86490_ok,t86491_ok,t86492_ok,t86493_ok]
  decide +kernel
def t50594 : CertTree := (.branch false t86484 [(1,t86485),(2,t86486),(4,t86487),(7,t86488)])
theorem t50594_ok : checkTreeNode 12 85 10 [1,0,0,5,0,2,6,0,9,3,4] [] [] t50594 = true := by
  dsimp only [t50594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86484_ok,t86485_ok,t86486_ok,t86487_ok,t86488_ok]
  decide +kernel
def t50593 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829089e3882),(625,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t50593_ok : checkTreeNode 12 85 10 [1,0,0,5,0,2,6,9,0,3,4] [] [] t50593 = true := by
  decide +kernel
def t50592 : CertTree := (.dual 9998 [(294,p 0xbae5a0e290614828841079a3082),(294,p 0x5d7290712830941469a3082),(294,p 0x174c841c38e1882),(294,p 0x5c942038e1882),(883,p 0x4c842038a1082)] [])
theorem t50592_ok : checkTreeNode 12 85 10 [1,0,0,5,9,2,6,0,0,3,4] [] [] t50592 = true := by
  decide +kernel
def t50591 : CertTree := (.branch false t86479 [(1,t86480),(4,t86481),(7,t86482),(8,t86483)])
theorem t50591_ok : checkTreeNode 12 85 10 [1,0,9,5,0,2,6,0,0,3,4] [] [] t50591 = true := by
  dsimp only [t50591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86479_ok,t86480_ok,t86481_ok,t86482_ok,t86483_ok]
  decide +kernel
def t50590 : CertTree := (.advance 0 2 t86478)
theorem t50590_ok : checkTreeNode 12 85 10 [1,9,0,5,0,2,6,0,0,3,4] [] [] t50590 = true := by
  dsimp only [t50590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86478_ok]
  decide +kernel
def t50589 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t50589_ok : checkTreeNode 12 85 10 [1,0,0,5,0,2,6,0,0,3,4] [9] [] t50589 = true := by
  decide +kernel
def t50588 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t50588_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,8,0,9,3,4] [] [] t50588 = true := by
  decide +kernel
def t50587 : CertTree := (.dual 10000 [(638,p 0x5cb4a05a4e2d262241481ca3162882),(213,p 0x5cb4a05a4e29261e394818a3122082),(1809,p 0xa1082)] [])
theorem t50587_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,8,9,0,3,4] [] [] t50587 = true := by
  decide +kernel
def t50586 : CertTree := (.conflictDup 2 4 4 6)
theorem t50586_ok : checkTreeNode 12 85 10 [1,0,6,5,9,2,8,0,0,3,4] [] [] t50586 = true := by
  decide +kernel
def t50585 : CertTree := (.conflictDup 0 2 5 7)
theorem t50585_ok : checkTreeNode 12 85 10 [1,9,6,5,0,2,8,0,0,3,4] [] [] t50585 = true := by
  decide +kernel
def t50584 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t50584_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,8,0,0,3,4] [9] [] t50584 = true := by
  decide +kernel
def t26410 : CertTree := (.branch false t50613 [(1,t50614),(2,t50615),(3,t50616),(6,t50617),(8,t50618)])
theorem t26410_ok : checkTreeNode 12 85 9 [1,0,0,0,6,2,0,5,0,3,4] [] [] t26410 = true := by
  dsimp only [t26410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50613_ok,t50614_ok,t50615_ok,t50616_ok,t50617_ok,t50618_ok]
  decide +kernel
def t26409 : CertTree := (.dual 40 [(1,p 0x2a49cc3c62905922082),(3,p 0x2641cc3c62905922082),(1,p 0x2641cc3462904922082),(3,p 0x2239cc34629048a1082)] [])
theorem t26409_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,0,5,8,3,4] [] [] t26409 = true := by
  decide +kernel
def t26408 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(834,p 0x48a1082)] [])
theorem t26408_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,8,5,0,3,4] [] [] t26408 = true := by
  decide +kernel
def t26407 : CertTree := (.dual 100 [(4,p 0xb9694172ce612728839069a3082),(5,p 0x5cb4a089073073946922082),(3,p 0x5cb4a0890730739448e1882),(9,p 0xa1082)] [])
theorem t26407_ok : checkTreeNode 12 85 9 [1,0,0,6,8,2,0,5,0,3,4] [] [] t26407 = true := by
  decide +kernel
def t26406 : CertTree := (.branch false t50608 [(1,t50609),(4,t50610),(6,t50611),(8,t50612)])
theorem t26406_ok : checkTreeNode 12 85 9 [1,0,8,6,0,2,0,5,0,3,4] [] [] t26406 = true := by
  dsimp only [t26406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50608_ok,t50609_ok,t50610_ok,t50611_ok,t50612_ok]
  decide +kernel
def t26405 : CertTree := (.advance 0 2 t50607)
theorem t26405_ok : checkTreeNode 12 85 9 [1,8,0,6,0,2,0,5,0,3,4] [] [] t26405 = true := by
  dsimp only [t26405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50607_ok]
  decide +kernel
def t26404 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t26404_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,0,5,0,3,4] [8] [] t26404 = true := by
  decide +kernel
def t26403 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t26403_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,0,5,8,3,4] [] [] t26403 = true := by
  decide +kernel
def t26402 : CertTree := (.dual 9998 [(208,p 0xb96940b49c5a4c44f1883122082),(625,p 0xb96940a49c524c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t26402_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,8,5,0,3,4] [] [] t26402 = true := by
  decide +kernel
def t26401 : CertTree := (.branch false t50602 [(1,t50603),(3,t50604),(6,t50605),(8,t50606)])
theorem t26401_ok : checkTreeNode 12 85 9 [1,0,6,0,8,2,0,5,0,3,4] [] [] t26401 = true := by
  dsimp only [t26401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50602_ok,t50603_ok,t50604_ok,t50605_ok,t50606_ok]
  decide +kernel
def t26400 : CertTree := (.branch false t50597 [(1,t50598),(4,t50599),(6,t50600),(8,t50601)])
theorem t26400_ok : checkTreeNode 12 85 9 [1,0,6,8,0,2,0,5,0,3,4] [] [] t26400 = true := by
  dsimp only [t26400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50597_ok,t50598_ok,t50599_ok,t50600_ok,t50601_ok]
  decide +kernel
def t26399 : CertTree := (.advance 0 2 t50596)
theorem t26399_ok : checkTreeNode 12 85 9 [1,8,6,0,0,2,0,5,0,3,4] [] [] t26399 = true := by
  dsimp only [t26399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50596_ok]
  decide +kernel
def t26398 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t26398_ok : checkTreeNode 12 85 9 [1,0,6,0,0,2,0,5,0,3,4] [8] [] t26398 = true := by
  decide +kernel
def t26397 : CertTree := (.dual 40 [(1,p 0x2a49cc3c62905922082),(3,p 0x2641cc3c62905922082),(1,p 0x2641cc3462904922082),(3,p 0x2239cc34629048a1082)] [])
theorem t26397_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,0,8,6,3,4] [] [] t26397 = true := by
  decide +kernel
def t26396 : CertTree := (.dual 10 [(1,p 0x5ca41c520c3c72906922082),(2,p 0x529438a1082)] [])
theorem t26396_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,8,0,6,3,4] [] [] t26396 = true := by
  decide +kernel
def t26395 : CertTree := (.conflictDup 3 5 8 11)
theorem t26395_ok : checkTreeNode 12 85 9 [1,0,0,5,8,2,0,0,6,3,4] [] [] t26395 = true := by
  decide +kernel
def t26394 : CertTree := (.conflictDup 2 4 8 11)
theorem t26394_ok : checkTreeNode 12 85 9 [1,0,8,5,0,2,0,0,6,3,4] [] [] t26394 = true := by
  decide +kernel
def t26393 : CertTree := (.conflictDup 0 2 8 10)
theorem t26393_ok : checkTreeNode 12 85 9 [1,8,0,5,0,2,0,0,6,3,4] [] [] t26393 = true := by
  decide +kernel
def t26392 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t26392_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,0,0,6,3,4] [8] [] t26392 = true := by
  decide +kernel
def t26391 : CertTree := (.dual 40 [(1,p 0x2a49cc3c62905922082),(3,p 0x2641cc3c62905922082),(1,p 0x2641cc3462904922082),(3,p 0x2239cc34629048a1082)] [])
theorem t26391_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,0,6,8,3,4] [] [] t26391 = true := by
  decide +kernel
def t26390 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(834,p 0x48a1082)] [])
theorem t26390_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,8,6,0,3,4] [] [] t26390 = true := by
  decide +kernel
def t26389 : CertTree := (.dual 9998 [(636,p 0xb96941728e610728839069a3082),(273,p 0xb96941120e60e72873906922082),(91,p 0xb94940739c48a1082),(909,p 0x25290a1082)] [])
theorem t26389_ok : checkTreeNode 12 85 9 [1,0,0,5,8,2,0,6,0,3,4] [] [] t26389 = true := by
  decide +kernel
def t26388 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(357,p 0x5cb4a0890730f18a4122082),(715,p 0x5ca4a0890730d18a4122082)] [])
theorem t26388_ok : checkTreeNode 12 85 9 [1,0,8,5,0,2,0,6,0,3,4] [] [] t26388 = true := by
  decide +kernel
def t26387 : CertTree := (.advance 0 2 t50595)
theorem t26387_ok : checkTreeNode 12 85 9 [1,8,0,5,0,2,0,6,0,3,4] [] [] t26387 = true := by
  dsimp only [t26387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50595_ok]
  decide +kernel
def t26386 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t26386_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,0,6,0,3,4] [8] [] t26386 = true := by
  decide +kernel
def t26385 : CertTree := (.branch false t50589 [(1,t50590),(2,t50591),(4,t50592),(7,t50593),(8,t50594)])
theorem t26385_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,6,0,0,3,4] [] [] t26385 = true := by
  dsimp only [t26385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50589_ok,t50590_ok,t50591_ok,t50592_ok,t50593_ok,t50594_ok]
  decide +kernel
def t26384 : CertTree := (.conflictDup 2 4 8 10)
theorem t26384_ok : checkTreeNode 12 85 9 [1,0,6,5,0,2,0,0,8,3,4] [] [] t26384 = true := by
  decide +kernel
def t26383 : CertTree := (.dual 10002 [(294,p 0xb9694172ce62241481ca31a3082),(294,p 0xb96941320e61e314818a3122082),(883,p 0x5ca4a0890730d18a4122082)] [])
theorem t26383_ok : checkTreeNode 12 85 9 [1,0,6,5,0,2,0,8,0,3,4] [] [] t26383 = true := by
  decide +kernel
def t26382 : CertTree := (.branch false t50584 [(1,t50585),(4,t50586),(7,t50587),(8,t50588)])
theorem t26382_ok : checkTreeNode 12 85 9 [1,0,6,5,0,2,8,0,0,3,4] [] [] t26382 = true := by
  dsimp only [t26382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50584_ok,t50585_ok,t50586_ok,t50587_ok,t50588_ok]
  decide +kernel
def t26381 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t26381_ok : checkTreeNode 12 85 9 [1,0,6,5,8,2,0,0,0,3,4] [] [] t26381 = true := by
  decide +kernel
def t26380 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26380_ok : checkTreeNode 12 85 9 [1,8,6,5,0,2,0,0,0,3,4] [] [] t26380 = true := by
  decide +kernel
def t26379 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t26379_ok : checkTreeNode 12 85 9 [1,0,6,5,0,2,0,0,0,3,4] [8] [] t26379 = true := by
  decide +kernel
def t13085 : CertTree := (.advance 4 6 t26410)
theorem t13085_ok : checkTreeNode 12 85 8 [1,0,0,0,6,2,0,5,0,3,4] [] [] t13085 = true := by
  dsimp only [t13085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26410_ok]
  decide +kernel
def t13084 : CertTree := (.branch false t26404 [(1,t26405),(2,t26406),(4,t26407),(6,t26408),(8,t26409)])
theorem t13084_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,5,0,3,4] [] [] t13084 = true := by
  dsimp only [t13084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26404_ok,t26405_ok,t26406_ok,t26407_ok,t26408_ok,t26409_ok]
  decide +kernel
def t13083 : CertTree := (.branch false t26398 [(1,t26399),(3,t26400),(4,t26401),(6,t26402),(8,t26403)])
theorem t13083_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,5,0,3,4] [] [] t13083 = true := by
  dsimp only [t13083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26398_ok,t26399_ok,t26400_ok,t26401_ok,t26402_ok,t26403_ok]
  decide +kernel
def t13082 : CertTree := (.branch false t26392 [(1,t26393),(2,t26394),(4,t26395),(6,t26396),(7,t26397)])
theorem t13082_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,0,6,3,4] [] [] t13082 = true := by
  dsimp only [t13082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26392_ok,t26393_ok,t26394_ok,t26395_ok,t26396_ok,t26397_ok]
  decide +kernel
def t13081 : CertTree := (.branch false t26386 [(1,t26387),(2,t26388),(4,t26389),(6,t26390),(8,t26391)])
theorem t13081_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,6,0,3,4] [] [] t13081 = true := by
  dsimp only [t13081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26386_ok,t26387_ok,t26388_ok,t26389_ok,t26390_ok,t26391_ok]
  decide +kernel
def t13080 : CertTree := (.advance 5 7 t26385)
theorem t13080_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,6,0,0,3,4] [] [] t13080 = true := by
  dsimp only [t13080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26385_ok]
  decide +kernel
def t13079 : CertTree := (.branch false t26379 [(1,t26380),(4,t26381),(6,t26382),(7,t26383),(8,t26384)])
theorem t13079_ok : checkTreeNode 12 85 8 [1,0,6,5,0,2,0,0,0,3,4] [] [] t13079 = true := by
  dsimp only [t13079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26379_ok,t26380_ok,t26381_ok,t26382_ok,t26383_ok,t26384_ok]
  decide +kernel
def t5767 : CertTree := (.dual 10001 [(234,p 0x5cb39879e6922082),(351,p 0x54739879a5922082),(351,p 0x4c739879a58e1882),(204,p 0x4c739879a48e1882),(410,p 0x3c739869648e1882),(146,p 0x3c739869648a1082),(29,p 0x3c739869638a1082),(1140,p 0x739c59238a1082)] [])
theorem t5767_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,5,6,3,4] [] [] t5767 = true := by
  decide +kernel
def t5766 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(2500,p 0x59238a1082)] [])
theorem t5766_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,5,0,3,4] [] [] t5766 = true := by
  decide +kernel
def t5765 : CertTree := (.advance 9 11 t13085)
theorem t5765_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,5,0,3,4] [] [] t5765 = true := by
  dsimp only [t5765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13085_ok]
  decide +kernel
def t5764 : CertTree := (.advance 9 11 t13084)
theorem t5764_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,5,0,3,4] [] [] t5764 = true := by
  dsimp only [t5764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13084_ok]
  decide +kernel
def t5763 : CertTree := (.advance 9 11 t13083)
theorem t5763_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,5,0,3,4] [] [] t5763 = true := by
  dsimp only [t5763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13083_ok]
  decide +kernel
def t5762 : CertTree := (.conflictDup 0 2 9 11)
theorem t5762_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,5,0,3,4] [] [] t5762 = true := by
  decide +kernel
def t5761 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t5761_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,5,0,3,4] [6] [] t5761 = true := by
  decide +kernel
def t5760 : CertTree := (.advance 9 11 t13082)
theorem t5760_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,0,6,3,4] [] [] t5760 = true := by
  dsimp only [t5760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13082_ok]
  decide +kernel
def t5759 : CertTree := (.advance 9 11 t13081)
theorem t5759_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,6,0,3,4] [] [] t5759 = true := by
  dsimp only [t5759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13081_ok]
  decide +kernel
def t5758 : CertTree := (.advance 9 11 t13080)
theorem t5758_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,6,0,0,3,4] [] [] t5758 = true := by
  dsimp only [t5758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13080_ok]
  decide +kernel
def t5757 : CertTree := (.dual 16 [(1,p 0x175d320e61072883906962882),(3,p 0x5d13c739848a1082),(1,p 0x111ce70a1082),(3,p 0x4210)] [])
theorem t5757_ok : checkTreeNode 12 85 7 [1,0,0,5,6,2,0,0,0,3,4] [] [] t5757 = true := by
  decide +kernel
def t5756 : CertTree := (.advance 9 11 t13079)
theorem t5756_ok : checkTreeNode 12 85 7 [1,0,6,5,0,2,0,0,0,3,4] [] [] t5756 = true := by
  dsimp only [t5756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13079_ok]
  decide +kernel
def t5755 : CertTree := (.conflictDup 0 2 9 11)
theorem t5755_ok : checkTreeNode 12 85 7 [1,6,0,5,0,2,0,0,0,3,4] [] [] t5755 = true := by
  decide +kernel
def t5754 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5754_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,0,0,3,4] [6] [] t5754 = true := by
  decide +kernel
def t2126 : CertTree := (.branch false t5761 [(1,t5762),(2,t5763),(3,t5764),(4,t5765),(6,t5766),(8,t5767)])
theorem t2126_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,5,0,3,4] [] [] t2126 = true := by
  dsimp only [t2126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5761_ok,t5762_ok,t5763_ok,t5764_ok,t5765_ok,t5766_ok,t5767_ok]
  decide +kernel
def t2125 : CertTree := (.conflictDup 5 7 9 11)
theorem t2125_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,5,0,0,3,4] [] [] t2125 = true := by
  decide +kernel
def t2124 : CertTree := (.conflictDup 4 6 9 11)
theorem t2124_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,0,0,0,3,4] [] [] t2124 = true := by
  decide +kernel
def t2123 : CertTree := (.branch false t5754 [(1,t5755),(2,t5756),(4,t5757),(6,t5758),(7,t5759),(8,t5760)])
theorem t2123_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,0,0,0,3,4] [] [] t2123 = true := by
  dsimp only [t2123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5754_ok,t5755_ok,t5756_ok,t5757_ok,t5758_ok,t5759_ok,t5760_ok]
  decide +kernel
end Pure12L85
