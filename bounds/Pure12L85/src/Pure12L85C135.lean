import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210924 : CertTree := (.conflictDup 0 4 7 10)
theorem t210924_ok : checkTreeNode 12 85 17 [4,2,16,7,12,1,10,15,9,5,3] [] [] t210924 = true := by
  decide +kernel
def t210923 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210923_ok : checkTreeNode 12 85 17 [4,2,0,7,12,1,10,15,9,5,3] [16] [] t210923 = true := by
  decide +kernel
def t210196 : CertTree := (.branch false t210923 [(2,t210924)])
theorem t210196_ok : checkTreeNode 12 85 16 [4,2,0,7,12,1,10,15,9,5,3] [] [] t210196 = true := by
  dsimp only [t210196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210923_ok,t210924_ok]
  decide +kernel
def t210195 : CertTree := (.conflictDup 1 3 8 11)
theorem t210195_ok : checkTreeNode 12 85 16 [4,2,15,7,12,1,10,0,9,5,3] [] [] t210195 = true := by
  decide +kernel
def t210194 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210194_ok : checkTreeNode 12 85 16 [4,2,0,7,12,1,10,0,9,5,3] [15] [] t210194 = true := by
  decide +kernel
def t208130 : CertTree := (.conflictDup 3 6 8 11)
theorem t208130_ok : checkTreeNode 12 85 15 [4,2,11,12,9,1,0,7,14,5,3] [] [] t208130 = true := by
  decide +kernel
def t208129 : CertTree := (.conflictDup 3 5 6 8)
theorem t208129_ok : checkTreeNode 12 85 15 [4,2,11,12,9,1,14,7,0,5,3] [] [] t208129 = true := by
  decide +kernel
def t208128 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t208128_ok : checkTreeNode 12 85 15 [4,2,11,12,9,1,0,7,0,5,3] [14] [] t208128 = true := by
  decide +kernel
def t208127 : CertTree := (.branch false t210194 [(2,t210195),(7,t210196)])
theorem t208127_ok : checkTreeNode 12 85 15 [4,2,0,7,12,1,10,0,9,5,3] [] [] t208127 = true := by
  dsimp only [t208127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210194_ok,t210195_ok,t210196_ok]
  decide +kernel
def t201620 : CertTree := (.conflictDup 3 6 8 11)
theorem t201620_ok : checkTreeNode 12 85 14 [4,2,12,11,9,1,0,7,13,5,3] [] [] t201620 = true := by
  decide +kernel
def t201619 : CertTree := (.conflictDup 3 5 6 8)
theorem t201619_ok : checkTreeNode 12 85 14 [4,2,12,11,9,1,13,7,0,5,3] [] [] t201619 = true := by
  decide +kernel
def t201618 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201618_ok : checkTreeNode 12 85 14 [4,2,12,11,9,1,0,7,0,5,3] [13] [] t201618 = true := by
  decide +kernel
def t201617 : CertTree := (.branch false t208128 [(6,t208129),(8,t208130)])
theorem t201617_ok : checkTreeNode 12 85 14 [4,2,11,12,9,1,0,7,0,5,3] [] [] t201617 = true := by
  dsimp only [t201617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208128_ok,t208129_ok,t208130_ok]
  decide +kernel
def t201616 : CertTree := (.conflictDup 4 6 8 10)
theorem t201616_ok : checkTreeNode 12 85 14 [4,2,0,7,13,1,10,12,9,5,3] [] [] t201616 = true := by
  decide +kernel
def t201615 : CertTree := (.conflictDup 0 4 7 10)
theorem t201615_ok : checkTreeNode 12 85 14 [4,2,13,7,0,1,10,12,9,5,3] [] [] t201615 = true := by
  decide +kernel
def t201614 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201614_ok : checkTreeNode 12 85 14 [4,2,0,7,0,1,10,12,9,5,3] [13] [] t201614 = true := by
  decide +kernel
def t201613 : CertTree := (.advance 8 10 t208127)
theorem t201613_ok : checkTreeNode 12 85 14 [4,2,0,7,12,1,10,0,9,5,3] [] [] t201613 = true := by
  dsimp only [t201613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208127_ok]
  decide +kernel
def t201612 : CertTree := (.conflictDup 4 7 7 9)
theorem t201612_ok : checkTreeNode 12 85 14 [4,2,0,7,13,1,9,12,11,5,3] [] [] t201612 = true := by
  decide +kernel
def t201611 : CertTree := (.conflictDup 0 3 8 11)
theorem t201611_ok : checkTreeNode 12 85 14 [4,2,13,7,0,1,9,12,11,5,3] [] [] t201611 = true := by
  decide +kernel
def t201610 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201610_ok : checkTreeNode 12 85 14 [4,2,0,7,0,1,9,12,11,5,3] [13] [] t201610 = true := by
  decide +kernel
def t186563 : CertTree := (.conflictDup 5 8 8 10)
theorem t186563_ok : checkTreeNode 12 85 13 [4,2,0,11,0,1,9,7,12,5,3] [] [] t186563 = true := by
  decide +kernel
def t186562 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t186562_ok : checkTreeNode 12 85 13 [4,2,0,11,12,1,9,7,0,5,3] [] [] t186562 = true := by
  decide +kernel
def t186561 : CertTree := (.dual 2 [(1,p 0xa4a4314a)] [])
theorem t186561_ok : checkTreeNode 12 85 13 [4,2,12,11,0,1,9,7,0,5,3] [] [] t186561 = true := by
  decide +kernel
def t186560 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186560_ok : checkTreeNode 12 85 13 [4,2,0,11,0,1,9,7,0,5,3] [12] [] t186560 = true := by
  decide +kernel
def t186559 : CertTree := (.conflictDup 3 5 8 11)
theorem t186559_ok : checkTreeNode 12 85 13 [4,2,0,11,9,1,0,7,12,5,3] [] [] t186559 = true := by
  decide +kernel
def t186558 : CertTree := (.conflictDup 3 5 5 8)
theorem t186558_ok : checkTreeNode 12 85 13 [4,2,0,11,9,1,12,7,0,5,3] [] [] t186558 = true := by
  decide +kernel
def t186557 : CertTree := (.branch false t201618 [(6,t201619),(8,t201620)])
theorem t186557_ok : checkTreeNode 12 85 13 [4,2,12,11,9,1,0,7,0,5,3] [] [] t186557 = true := by
  dsimp only [t186557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201618_ok,t201619_ok,t201620_ok]
  decide +kernel
def t186556 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186556_ok : checkTreeNode 12 85 13 [4,2,0,11,9,1,0,7,0,5,3] [12] [] t186556 = true := by
  decide +kernel
def t186555 : CertTree := (.conflictDup 0 3 8 10)
theorem t186555_ok : checkTreeNode 12 85 13 [4,2,11,0,9,1,0,7,12,5,3] [] [] t186555 = true := by
  decide +kernel
def t186554 : CertTree := (.conflictDup 1 3 5 7)
theorem t186554_ok : checkTreeNode 12 85 13 [4,2,11,0,9,1,12,7,0,5,3] [] [] t186554 = true := by
  decide +kernel
def t186553 : CertTree := (.advance 1 3 t201617)
theorem t186553_ok : checkTreeNode 12 85 13 [4,2,11,12,9,1,0,7,0,5,3] [] [] t186553 = true := by
  dsimp only [t186553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201617_ok]
  decide +kernel
def t186552 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186552_ok : checkTreeNode 12 85 13 [4,2,11,0,9,1,0,7,0,5,3] [12] [] t186552 = true := by
  decide +kernel
def t186551 : CertTree := (.conflictDup 6 8 8 10)
theorem t186551_ok : checkTreeNode 12 85 13 [4,2,0,9,0,1,10,7,12,5,3] [] [] t186551 = true := by
  decide +kernel
def t186550 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t186550_ok : checkTreeNode 12 85 13 [4,2,0,9,12,1,10,7,0,5,3] [] [] t186550 = true := by
  decide +kernel
def t186549 : CertTree := (.conflictDup 0 3 5 8)
theorem t186549_ok : checkTreeNode 12 85 13 [4,2,12,9,0,1,10,7,0,5,3] [] [] t186549 = true := by
  decide +kernel
def t186548 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186548_ok : checkTreeNode 12 85 13 [4,2,0,9,0,1,10,7,0,5,3] [12] [] t186548 = true := by
  decide +kernel
def t186547 : CertTree := (.conflictDup 3 6 8 11)
theorem t186547_ok : checkTreeNode 12 85 13 [4,2,0,9,10,1,0,7,12,5,3] [] [] t186547 = true := by
  decide +kernel
def t186546 : CertTree := (.conflictDup 3 5 6 8)
theorem t186546_ok : checkTreeNode 12 85 13 [4,2,0,9,10,1,12,7,0,5,3] [] [] t186546 = true := by
  decide +kernel
def t186545 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186545_ok : checkTreeNode 12 85 13 [4,2,12,9,10,1,0,7,0,5,3] [] [] t186545 = true := by
  decide +kernel
def t186544 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186544_ok : checkTreeNode 12 85 13 [4,2,0,9,10,1,0,7,0,5,3] [12] [] t186544 = true := by
  decide +kernel
def t186543 : CertTree := (.branch false t201614 [(2,t201615),(4,t201616)])
theorem t186543_ok : checkTreeNode 12 85 13 [4,2,0,7,0,1,10,12,9,5,3] [] [] t186543 = true := by
  dsimp only [t186543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201614_ok,t201615_ok,t201616_ok]
  decide +kernel
def t186542 : CertTree := (.advance 4 6 t201613)
theorem t186542_ok : checkTreeNode 12 85 13 [4,2,0,7,12,1,10,0,9,5,3] [] [] t186542 = true := by
  dsimp only [t186542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201613_ok]
  decide +kernel
def t186541 : CertTree := (.conflictDup 1 3 8 10)
theorem t186541_ok : checkTreeNode 12 85 13 [4,2,12,7,0,1,10,0,9,5,3] [] [] t186541 = true := by
  decide +kernel
def t186540 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186540_ok : checkTreeNode 12 85 13 [4,2,0,7,0,1,10,0,9,5,3] [12] [] t186540 = true := by
  decide +kernel
def t186539 : CertTree := (.conflictDup 5 8 8 11)
theorem t186539_ok : checkTreeNode 12 85 13 [4,2,0,7,0,1,10,9,12,5,3] [] [] t186539 = true := by
  decide +kernel
def t186538 : CertTree := (.conflictDup 3 5 6 8)
theorem t186538_ok : checkTreeNode 12 85 13 [4,2,0,7,12,1,10,9,0,5,3] [] [] t186538 = true := by
  decide +kernel
def t186537 : CertTree := (.conflictDup 2 4 6 8)
theorem t186537_ok : checkTreeNode 12 85 13 [4,2,12,7,0,1,10,9,0,5,3] [] [] t186537 = true := by
  decide +kernel
def t186536 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186536_ok : checkTreeNode 12 85 13 [4,2,0,7,0,1,10,9,0,5,3] [12] [] t186536 = true := by
  decide +kernel
def t186535 : CertTree := (.conflictDup 3 5 8 10)
theorem t186535_ok : checkTreeNode 12 85 13 [4,2,0,7,10,1,0,9,12,5,3] [] [] t186535 = true := by
  decide +kernel
def t186534 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186534_ok : checkTreeNode 12 85 13 [4,2,0,7,10,1,12,9,0,5,3] [] [] t186534 = true := by
  decide +kernel
def t186533 : CertTree := (.conflictDup 0 3 3 6)
theorem t186533_ok : checkTreeNode 12 85 13 [4,2,12,7,10,1,0,9,0,5,3] [] [] t186533 = true := by
  decide +kernel
def t186532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186532_ok : checkTreeNode 12 85 13 [4,2,0,7,10,1,0,9,0,5,3] [12] [] t186532 = true := by
  decide +kernel
def t186531 : CertTree := (.branch false t201610 [(2,t201611),(4,t201612)])
theorem t186531_ok : checkTreeNode 12 85 13 [4,2,0,7,0,1,9,12,11,5,3] [] [] t186531 = true := by
  dsimp only [t186531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201610_ok,t201611_ok,t201612_ok]
  decide +kernel
def t186530 : CertTree := (.conflictDup 3 5 8 11)
theorem t186530_ok : checkTreeNode 12 85 13 [4,2,0,7,12,1,9,0,11,5,3] [] [] t186530 = true := by
  decide +kernel
def t186529 : CertTree := (.conflictDup 2 4 8 11)
theorem t186529_ok : checkTreeNode 12 85 13 [4,2,12,7,0,1,9,0,11,5,3] [] [] t186529 = true := by
  decide +kernel
def t186528 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186528_ok : checkTreeNode 12 85 13 [4,2,0,7,0,1,9,0,11,5,3] [12] [] t186528 = true := by
  decide +kernel
def t186527 : CertTree := (.conflictDup 6 8 8 11)
theorem t186527_ok : checkTreeNode 12 85 13 [4,2,0,7,0,1,9,11,12,5,3] [] [] t186527 = true := by
  decide +kernel
def t186526 : CertTree := (.conflictDup 3 6 6 8)
theorem t186526_ok : checkTreeNode 12 85 13 [4,2,0,7,12,1,9,11,0,5,3] [] [] t186526 = true := by
  decide +kernel
def t186525 : CertTree := (.conflictDup 1 4 5 8)
theorem t186525_ok : checkTreeNode 12 85 13 [4,2,12,7,0,1,9,11,0,5,3] [] [] t186525 = true := by
  decide +kernel
def t186524 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186524_ok : checkTreeNode 12 85 13 [4,2,0,7,0,1,9,11,0,5,3] [12] [] t186524 = true := by
  decide +kernel
def t186523 : CertTree := (.conflictDup 3 6 8 10)
theorem t186523_ok : checkTreeNode 12 85 13 [4,2,0,7,9,1,0,11,12,5,3] [] [] t186523 = true := by
  decide +kernel
def t186522 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186522_ok : checkTreeNode 12 85 13 [4,2,0,7,9,1,12,11,0,5,3] [] [] t186522 = true := by
  decide +kernel
def t186521 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t186521_ok : checkTreeNode 12 85 13 [4,2,12,7,9,1,0,11,0,5,3] [] [] t186521 = true := by
  decide +kernel
def t186520 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186520_ok : checkTreeNode 12 85 13 [4,2,0,7,9,1,0,11,0,5,3] [12] [] t186520 = true := by
  decide +kernel
def t157678 : CertTree := (.conflictDup 6 8 8 10)
theorem t157678_ok : checkTreeNode 12 85 12 [4,2,0,0,0,1,9,7,11,5,3] [] [] t157678 = true := by
  decide +kernel
def t157677 : CertTree := (.dual 10004 [(435,p 0x5cb4a05a4e2d261692913c718830c2),(435,p 0xb96940d24418818c2),(869,p 0x94a448e18c4)] [])
theorem t157677_ok : checkTreeNode 12 85 12 [4,2,0,0,11,1,9,7,0,5,3] [] [] t157677 = true := by
  decide +kernel
def t157676 : CertTree := (.branch false t186560 [(2,t186561),(4,t186562),(8,t186563)])
theorem t157676_ok : checkTreeNode 12 85 12 [4,2,0,11,0,1,9,7,0,5,3] [] [] t157676 = true := by
  dsimp only [t157676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186560_ok,t186561_ok,t186562_ok,t186563_ok]
  decide +kernel
def t157675 : CertTree := (.conflictDup 0 3 5 8)
theorem t157675_ok : checkTreeNode 12 85 12 [4,2,11,0,0,1,9,7,0,5,3] [] [] t157675 = true := by
  decide +kernel
def t157674 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t157674_ok : checkTreeNode 12 85 12 [4,2,0,0,0,1,9,7,0,5,3] [11] [] t157674 = true := by
  decide +kernel
def t157673 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t157673_ok : checkTreeNode 12 85 12 [4,2,0,0,9,1,0,7,11,5,3] [] [] t157673 = true := by
  decide +kernel
def t157672 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(1,p 0xb92940b1c318818c2),(3,p 0x94a448e18c4)] [])
theorem t157672_ok : checkTreeNode 12 85 12 [4,2,0,0,9,1,11,7,0,5,3] [] [] t157672 = true := by
  decide +kernel
def t157671 : CertTree := (.branch false t186556 [(2,t186557),(6,t186558),(8,t186559)])
theorem t157671_ok : checkTreeNode 12 85 12 [4,2,0,11,9,1,0,7,0,5,3] [] [] t157671 = true := by
  dsimp only [t157671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186556_ok,t186557_ok,t186558_ok,t186559_ok]
  decide +kernel
def t157670 : CertTree := (.branch false t186552 [(3,t186553),(6,t186554),(8,t186555)])
theorem t157670_ok : checkTreeNode 12 85 12 [4,2,11,0,9,1,0,7,0,5,3] [] [] t157670 = true := by
  dsimp only [t157670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186552_ok,t186553_ok,t186554_ok,t186555_ok]
  decide +kernel
def t157669 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157669_ok : checkTreeNode 12 85 12 [4,2,0,0,9,1,0,7,0,5,3] [11] [] t157669 = true := by
  decide +kernel
def t157668 : CertTree := (.branch false t186548 [(2,t186549),(4,t186550),(8,t186551)])
theorem t157668_ok : checkTreeNode 12 85 12 [4,2,0,9,0,1,10,7,0,5,3] [] [] t157668 = true := by
  dsimp only [t157668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186548_ok,t186549_ok,t186550_ok,t186551_ok]
  decide +kernel
def t157667 : CertTree := (.branch false t186544 [(2,t186545),(6,t186546),(8,t186547)])
theorem t157667_ok : checkTreeNode 12 85 12 [4,2,0,9,10,1,0,7,0,5,3] [] [] t157667 = true := by
  dsimp only [t157667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186544_ok,t186545_ok,t186546_ok,t186547_ok]
  decide +kernel
def t157666 : CertTree := (.branch false t186540 [(2,t186541),(4,t186542),(7,t186543)])
theorem t157666_ok : checkTreeNode 12 85 12 [4,2,0,7,0,1,10,0,9,5,3] [] [] t157666 = true := by
  dsimp only [t157666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186540_ok,t186541_ok,t186542_ok,t186543_ok]
  decide +kernel
def t157665 : CertTree := (.branch false t186536 [(2,t186537),(4,t186538),(8,t186539)])
theorem t157665_ok : checkTreeNode 12 85 12 [4,2,0,7,0,1,10,9,0,5,3] [] [] t157665 = true := by
  dsimp only [t157665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186536_ok,t186537_ok,t186538_ok,t186539_ok]
  decide +kernel
def t157664 : CertTree := (.branch false t186532 [(2,t186533),(6,t186534),(8,t186535)])
theorem t157664_ok : checkTreeNode 12 85 12 [4,2,0,7,10,1,0,9,0,5,3] [] [] t157664 = true := by
  dsimp only [t157664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186532_ok,t186533_ok,t186534_ok,t186535_ok]
  decide +kernel
def t157663 : CertTree := (.branch false t186528 [(2,t186529),(4,t186530),(7,t186531)])
theorem t157663_ok : checkTreeNode 12 85 12 [4,2,0,7,0,1,9,0,11,5,3] [] [] t157663 = true := by
  dsimp only [t157663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186528_ok,t186529_ok,t186530_ok,t186531_ok]
  decide +kernel
def t157662 : CertTree := (.branch false t186524 [(2,t186525),(4,t186526),(8,t186527)])
theorem t157662_ok : checkTreeNode 12 85 12 [4,2,0,7,0,1,9,11,0,5,3] [] [] t157662 = true := by
  dsimp only [t157662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186524_ok,t186525_ok,t186526_ok,t186527_ok]
  decide +kernel
def t157661 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t157661_ok : checkTreeNode 12 85 12 [4,2,0,7,11,1,9,0,0,5,3] [] [] t157661 = true := by
  decide +kernel
def t157660 : CertTree := (.dual 5 [(1,p 0xba6420e21061e3148),(1,p 0x264210)] [])
theorem t157660_ok : checkTreeNode 12 85 12 [4,2,11,7,0,1,9,0,0,5,3] [] [] t157660 = true := by
  decide +kernel
def t157659 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157659_ok : checkTreeNode 12 85 12 [4,2,0,7,0,1,9,0,0,5,3] [11] [] t157659 = true := by
  decide +kernel
def t157658 : CertTree := (.conflictDup 3 5 8 10)
theorem t157658_ok : checkTreeNode 12 85 12 [4,2,0,7,9,1,0,0,11,5,3] [] [] t157658 = true := by
  decide +kernel
def t157657 : CertTree := (.branch false t186520 [(2,t186521),(6,t186522),(8,t186523)])
theorem t157657_ok : checkTreeNode 12 85 12 [4,2,0,7,9,1,0,11,0,5,3] [] [] t157657 = true := by
  dsimp only [t157657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186520_ok,t186521_ok,t186522_ok,t186523_ok]
  decide +kernel
def t157656 : CertTree := (.dual 10002 [(1429,p 0x1754841c420c24418820c2),(1428,p 0x54842018c6),(1429,p 0x4210)] [])
theorem t157656_ok : checkTreeNode 12 85 12 [4,2,0,7,9,1,11,0,0,5,3] [] [] t157656 = true := by
  decide +kernel
def t157655 : CertTree := (.conflictDup 0 3 3 6)
theorem t157655_ok : checkTreeNode 12 85 12 [4,2,11,7,9,1,0,0,0,5,3] [] [] t157655 = true := by
  decide +kernel
def t157654 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t157654_ok : checkTreeNode 12 85 12 [4,2,0,7,9,1,0,0,0,5,3] [11] [] t157654 = true := by
  decide +kernel
def t117713 : CertTree := (.branch false t157674 [(2,t157675),(3,t157676),(4,t157677),(8,t157678)])
theorem t117713_ok : checkTreeNode 12 85 11 [4,2,0,0,0,1,9,7,0,5,3] [] [] t117713 = true := by
  dsimp only [t117713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157674_ok,t157675_ok,t157676_ok,t157677_ok,t157678_ok]
  decide +kernel
def t117712 : CertTree := (.branch false t157669 [(2,t157670),(3,t157671),(6,t157672),(8,t157673)])
theorem t117712_ok : checkTreeNode 12 85 11 [4,2,0,0,9,1,0,7,0,5,3] [] [] t117712 = true := by
  dsimp only [t117712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157669_ok,t157670_ok,t157671_ok,t157672_ok,t157673_ok]
  decide +kernel
def t117711 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117711_ok : checkTreeNode 12 85 11 [4,2,0,9,0,1,0,7,10,5,3] [] [] t117711 = true := by
  decide +kernel
def t117710 : CertTree := (.advance 5 7 t157668)
theorem t117710_ok : checkTreeNode 12 85 11 [4,2,0,9,0,1,10,7,0,5,3] [] [] t117710 = true := by
  dsimp only [t117710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157668_ok]
  decide +kernel
def t117709 : CertTree := (.advance 4 6 t157667)
theorem t117709_ok : checkTreeNode 12 85 11 [4,2,0,9,10,1,0,7,0,5,3] [] [] t117709 = true := by
  dsimp only [t117709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157667_ok]
  decide +kernel
def t117708 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117708_ok : checkTreeNode 12 85 11 [4,2,10,9,0,1,0,7,0,5,3] [] [] t117708 = true := by
  decide +kernel
def t117707 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117707_ok : checkTreeNode 12 85 11 [4,2,0,9,0,1,0,7,0,5,3] [10] [] t117707 = true := by
  decide +kernel
def t117706 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117706_ok : checkTreeNode 12 85 11 [4,2,0,7,0,1,0,10,9,5,3] [] [] t117706 = true := by
  decide +kernel
def t117705 : CertTree := (.advance 5 7 t157666)
theorem t117705_ok : checkTreeNode 12 85 11 [4,2,0,7,0,1,10,0,9,5,3] [] [] t117705 = true := by
  dsimp only [t117705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157666_ok]
  decide +kernel
def t117704 : CertTree := (.conflictDup 3 5 8 11)
theorem t117704_ok : checkTreeNode 12 85 11 [4,2,0,7,10,1,0,0,9,5,3] [] [] t117704 = true := by
  decide +kernel
def t117703 : CertTree := (.conflictDup 2 4 8 11)
theorem t117703_ok : checkTreeNode 12 85 11 [4,2,10,7,0,1,0,0,9,5,3] [] [] t117703 = true := by
  decide +kernel
def t117702 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117702_ok : checkTreeNode 12 85 11 [4,2,0,7,0,1,0,0,9,5,3] [10] [] t117702 = true := by
  decide +kernel
def t117701 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117701_ok : checkTreeNode 12 85 11 [4,2,0,7,0,1,0,9,10,5,3] [] [] t117701 = true := by
  decide +kernel
def t117700 : CertTree := (.advance 5 7 t157665)
theorem t117700_ok : checkTreeNode 12 85 11 [4,2,0,7,0,1,10,9,0,5,3] [] [] t117700 = true := by
  dsimp only [t117700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157665_ok]
  decide +kernel
def t117699 : CertTree := (.advance 4 6 t157664)
theorem t117699_ok : checkTreeNode 12 85 11 [4,2,0,7,10,1,0,9,0,5,3] [] [] t117699 = true := by
  dsimp only [t117699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157664_ok]
  decide +kernel
def t117698 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117698_ok : checkTreeNode 12 85 11 [4,2,10,7,0,1,0,9,0,5,3] [] [] t117698 = true := by
  decide +kernel
def t117697 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117697_ok : checkTreeNode 12 85 11 [4,2,0,7,0,1,0,9,0,5,3] [10] [] t117697 = true := by
  decide +kernel
def t117696 : CertTree := (.branch false t157659 [(2,t157660),(4,t157661),(7,t157662),(8,t157663)])
theorem t117696_ok : checkTreeNode 12 85 11 [4,2,0,7,0,1,9,0,0,5,3] [] [] t117696 = true := by
  dsimp only [t117696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157659_ok,t157660_ok,t157661_ok,t157662_ok,t157663_ok]
  decide +kernel
def t117695 : CertTree := (.branch false t157654 [(2,t157655),(6,t157656),(7,t157657),(8,t157658)])
theorem t117695_ok : checkTreeNode 12 85 11 [4,2,0,7,9,1,0,0,0,5,3] [] [] t117695 = true := by
  dsimp only [t117695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157654_ok,t157655_ok,t157656_ok,t157657_ok,t157658_ok]
  decide +kernel
def t78873 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t78873_ok : checkTreeNode 12 85 10 [4,2,0,0,0,1,0,7,9,5,3] [] [] t78873 = true := by
  decide +kernel
def t78872 : CertTree := (.advance 5 7 t117713)
theorem t78872_ok : checkTreeNode 12 85 10 [4,2,0,0,0,1,9,7,0,5,3] [] [] t78872 = true := by
  dsimp only [t78872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117713_ok]
  decide +kernel
def t78871 : CertTree := (.advance 4 6 t117712)
theorem t78871_ok : checkTreeNode 12 85 10 [4,2,0,0,9,1,0,7,0,5,3] [] [] t78871 = true := by
  dsimp only [t78871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117712_ok]
  decide +kernel
def t78870 : CertTree := (.branch false t117707 [(2,t117708),(4,t117709),(6,t117710),(8,t117711)])
theorem t78870_ok : checkTreeNode 12 85 10 [4,2,0,9,0,1,0,7,0,5,3] [] [] t78870 = true := by
  dsimp only [t78870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117707_ok,t117708_ok,t117709_ok,t117710_ok,t117711_ok]
  decide +kernel
def t78869 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] [])
theorem t78869_ok : checkTreeNode 12 85 10 [4,2,9,0,0,1,0,7,0,5,3] [] [] t78869 = true := by
  decide +kernel
def t78868 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t78868_ok : checkTreeNode 12 85 10 [4,2,0,0,0,1,0,7,0,5,3] [9] [] t78868 = true := by
  decide +kernel
def t78867 : CertTree := (.branch false t117702 [(2,t117703),(4,t117704),(6,t117705),(7,t117706)])
theorem t78867_ok : checkTreeNode 12 85 10 [4,2,0,7,0,1,0,0,9,5,3] [] [] t78867 = true := by
  dsimp only [t78867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117702_ok,t117703_ok,t117704_ok,t117705_ok,t117706_ok]
  decide +kernel
def t78866 : CertTree := (.branch false t117697 [(2,t117698),(4,t117699),(6,t117700),(8,t117701)])
theorem t78866_ok : checkTreeNode 12 85 10 [4,2,0,7,0,1,0,9,0,5,3] [] [] t78866 = true := by
  dsimp only [t78866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117697_ok,t117698_ok,t117699_ok,t117700_ok,t117701_ok]
  decide +kernel
def t78865 : CertTree := (.advance 5 7 t117696)
theorem t78865_ok : checkTreeNode 12 85 10 [4,2,0,7,0,1,9,0,0,5,3] [] [] t78865 = true := by
  dsimp only [t78865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117696_ok]
  decide +kernel
def t78864 : CertTree := (.advance 4 6 t117695)
theorem t78864_ok : checkTreeNode 12 85 10 [4,2,0,7,9,1,0,0,0,5,3] [] [] t78864 = true := by
  dsimp only [t78864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117695_ok]
  decide +kernel
def t78863 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t78863_ok : checkTreeNode 12 85 10 [4,2,9,7,0,1,0,0,0,5,3] [] [] t78863 = true := by
  decide +kernel
def t78862 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78862_ok : checkTreeNode 12 85 10 [4,2,0,7,0,1,0,0,0,5,3] [9] [] t78862 = true := by
  decide +kernel
def t78861 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t78861_ok : checkTreeNode 12 85 10 [4,2,0,8,0,1,0,9,5,7,3] [] [] t78861 = true := by
  decide +kernel
def t78860 : CertTree := (.conflictDup 5 7 9 11)
theorem t78860_ok : checkTreeNode 12 85 10 [4,2,0,8,0,1,9,0,5,7,3] [] [] t78860 = true := by
  decide +kernel
def t78859 : CertTree := (.conflictDup 4 6 9 11)
theorem t78859_ok : checkTreeNode 12 85 10 [4,2,0,8,9,1,0,0,5,7,3] [] [] t78859 = true := by
  decide +kernel
def t78858 : CertTree := (.conflictDup 0 3 8 11)
theorem t78858_ok : checkTreeNode 12 85 10 [4,2,9,8,0,1,0,0,5,7,3] [] [] t78858 = true := by
  decide +kernel
def t78857 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78857_ok : checkTreeNode 12 85 10 [4,2,0,8,0,1,0,0,5,7,3] [9] [] t78857 = true := by
  decide +kernel
def t78856 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t78856_ok : checkTreeNode 12 85 10 [4,2,0,7,0,1,0,9,5,8,3] [] [] t78856 = true := by
  decide +kernel
def t78855 : CertTree := (.dual 10001 [(1071,p 0x2e4a0e25061e394824418820c2),(715,p 0x25081e314824418818c2)] [])
theorem t78855_ok : checkTreeNode 12 85 10 [4,2,0,7,0,1,9,0,5,8,3] [] [] t78855 = true := by
  decide +kernel
def t78854 : CertTree := (.conflictDup 3 5 8 11)
theorem t78854_ok : checkTreeNode 12 85 10 [4,2,0,7,9,1,0,0,5,8,3] [] [] t78854 = true := by
  decide +kernel
def t78853 : CertTree := (.conflictDup 1 3 9 11)
theorem t78853_ok : checkTreeNode 12 85 10 [4,2,9,7,0,1,0,0,5,8,3] [] [] t78853 = true := by
  decide +kernel
def t78852 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78852_ok : checkTreeNode 12 85 10 [4,2,0,7,0,1,0,0,5,8,3] [9] [] t78852 = true := by
  decide +kernel
def t78851 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t78851_ok : checkTreeNode 12 85 10 [4,2,0,5,0,1,0,9,8,7,3] [] [] t78851 = true := by
  decide +kernel
def t78850 : CertTree := (.conflictDup 5 7 9 11)
theorem t78850_ok : checkTreeNode 12 85 10 [4,2,0,5,0,1,9,0,8,7,3] [] [] t78850 = true := by
  decide +kernel
def t78849 : CertTree := (.conflictDup 4 6 9 11)
theorem t78849_ok : checkTreeNode 12 85 10 [4,2,0,5,9,1,0,0,8,7,3] [] [] t78849 = true := by
  decide +kernel
def t78848 : CertTree := (.conflictDup 0 3 8 10)
theorem t78848_ok : checkTreeNode 12 85 10 [4,2,9,5,0,1,0,0,8,7,3] [] [] t78848 = true := by
  decide +kernel
def t78847 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78847_ok : checkTreeNode 12 85 10 [4,2,0,5,0,1,0,0,8,7,3] [9] [] t78847 = true := by
  decide +kernel
def t42988 : CertTree := (.branch false t78868 [(2,t78869),(3,t78870),(4,t78871),(6,t78872),(8,t78873)])
theorem t42988_ok : checkTreeNode 12 85 9 [4,2,0,0,0,1,0,7,0,5,3] [] [] t42988 = true := by
  dsimp only [t42988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78868_ok,t78869_ok,t78870_ok,t78871_ok,t78872_ok,t78873_ok]
  decide +kernel
def t42987 : CertTree := (.branch false t78862 [(2,t78863),(4,t78864),(6,t78865),(7,t78866),(8,t78867)])
theorem t42987_ok : checkTreeNode 12 85 9 [4,2,0,7,0,1,0,0,0,5,3] [] [] t42987 = true := by
  dsimp only [t42987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78862_ok,t78863_ok,t78864_ok,t78865_ok,t78866_ok,t78867_ok]
  decide +kernel
def t42986 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42986_ok : checkTreeNode 12 85 9 [4,2,0,0,0,1,0,8,5,7,3] [] [] t42986 = true := by
  decide +kernel
def t42985 : CertTree := (.dual 10000 [(909,p 0x5c941c4a0c3cd24418820c2),(1818,p 0x21081a48e18c4),(909,p 0x842069218c6),(1819,p 0x2108)] [])
theorem t42985_ok : checkTreeNode 12 85 9 [4,2,0,0,0,1,8,0,5,7,3] [] [] t42985 = true := by
  decide +kernel
def t42984 : CertTree := (.dual 4 [(1,p 0x2a78e730d1c318818c2),(1,p 0x44f1ce61218c6)] [])
theorem t42984_ok : checkTreeNode 12 85 9 [4,2,0,0,8,1,0,0,5,7,3] [] [] t42984 = true := by
  decide +kernel
def t42983 : CertTree := (.branch false t78857 [(2,t78858),(4,t78859),(6,t78860),(7,t78861)])
theorem t42983_ok : checkTreeNode 12 85 9 [4,2,0,8,0,1,0,0,5,7,3] [] [] t42983 = true := by
  dsimp only [t42983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78857_ok,t78858_ok,t78859_ok,t78860_ok,t78861_ok]
  decide +kernel
def t42982 : CertTree := (.conflictDup 1 3 9 11)
theorem t42982_ok : checkTreeNode 12 85 9 [4,2,8,0,0,1,0,0,5,7,3] [] [] t42982 = true := by
  decide +kernel
def t42981 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t42981_ok : checkTreeNode 12 85 9 [4,2,0,0,0,1,0,0,5,7,3] [8] [] t42981 = true := by
  decide +kernel
def t42980 : CertTree := (.branch false t78852 [(2,t78853),(4,t78854),(6,t78855),(7,t78856)])
theorem t42980_ok : checkTreeNode 12 85 9 [4,2,0,7,0,1,0,0,5,8,3] [] [] t42980 = true := by
  dsimp only [t42980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78852_ok,t78853_ok,t78854_ok,t78855_ok,t78856_ok]
  decide +kernel
def t42979 : CertTree := (.dual 10002 [(294,p 0x172d4916a4172ce626414834618830c2),(882,p 0x172d4916a41120e61e314824418820c2),(295,p 0x172d4916a41120e61a314824318818c2)] [])
theorem t42979_ok : checkTreeNode 12 85 9 [4,2,0,7,0,1,0,8,5,0,3] [] [] t42979 = true := by
  decide +kernel
def t42978 : CertTree := (.dual 10002 [(1111,p 0x172d492a4a0e25061e394824418820c2),(556,p 0x172d4926420e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t42978_ok : checkTreeNode 12 85 9 [4,2,0,7,0,1,8,0,5,0,3] [] [] t42978 = true := by
  decide +kernel
def t42977 : CertTree := (.dual 10000 [(128,p 0x172d492eb96730939449c834618830c2),(598,p 0x172d492e992730839439c834618830c2),(1283,p 0xb96a4933c739818c6)] [])
theorem t42977_ok : checkTreeNode 12 85 9 [4,2,0,7,8,1,0,0,5,0,3] [] [] t42977 = true := by
  decide +kernel
def t42976 : CertTree := (.dual 10000 [(833,p 0x5cb524ba641cc3c62902946),(834,p 0x2e5a924d120e61e3148),(416,p 0xb96a4933c7398314a)] [])
theorem t42976_ok : checkTreeNode 12 85 9 [4,2,8,7,0,1,0,0,5,0,3] [] [] t42976 = true := by
  decide +kernel
def t42975 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t42975_ok : checkTreeNode 12 85 9 [4,2,0,7,0,1,0,0,5,0,3] [8] [] t42975 = true := by
  decide +kernel
def t42974 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42974_ok : checkTreeNode 12 85 9 [4,2,0,0,0,1,0,5,8,7,3] [] [] t42974 = true := by
  decide +kernel
def t42973 : CertTree := (.dual 9 [(1,p 0xb96940949c4a4c44f24418820c2),(1,p 0x4a523491c318818c2)] [])
theorem t42973_ok : checkTreeNode 12 85 9 [4,2,0,0,0,1,8,5,0,7,3] [] [] t42973 = true := by
  decide +kernel
def t42972 : CertTree := (.dual 10001 [(345,p 0xb9694172ce612729134618830c2),(172,p 0xb96941324e610728d34618820c2),(690,p 0xb96941120e60e728d24418818c2),(690,p 0x18c6)] [])
theorem t42972_ok : checkTreeNode 12 85 9 [4,2,0,0,8,1,0,5,0,7,3] [] [] t42972 = true := by
  decide +kernel
def t42971 : CertTree := (.dual 9996 [(333,p 0xb9694172ce626414834618830c2),(667,p 0xb96941120e61e314824418820c2),(333,p 0xb94941120e61e314824418820c2)] [])
theorem t42971_ok : checkTreeNode 12 85 9 [4,2,0,8,0,1,0,5,0,7,3] [] [] t42971 = true := by
  decide +kernel
def t42970 : CertTree := (.conflictDup 1 3 9 11)
theorem t42970_ok : checkTreeNode 12 85 9 [4,2,8,0,0,1,0,5,0,7,3] [] [] t42970 = true := by
  decide +kernel
def t42969 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t42969_ok : checkTreeNode 12 85 9 [4,2,0,0,0,1,0,5,0,7,3] [8] [] t42969 = true := by
  decide +kernel
def t42968 : CertTree := (.branch false t78847 [(2,t78848),(4,t78849),(6,t78850),(7,t78851)])
theorem t42968_ok : checkTreeNode 12 85 9 [4,2,0,5,0,1,0,0,8,7,3] [] [] t42968 = true := by
  dsimp only [t42968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78847_ok,t78848_ok,t78849_ok,t78850_ok,t78851_ok]
  decide +kernel
def t42967 : CertTree := (.dual 9996 [(333,p 0xb9694172ce626414834618830c2),(667,p 0xb96941120e61e314824418820c2),(333,p 0xb94941120e61e314824418820c2)] [])
theorem t42967_ok : checkTreeNode 12 85 9 [4,2,0,5,0,1,0,8,0,7,3] [] [] t42967 = true := by
  decide +kernel
def t42966 : CertTree := (.dual 10002 [(294,p 0xbae5a0e2d062641483c618830c2),(147,p 0xbae4a0e25061e394824418820c2),(883,p 0xbaa420e21061e314824418820c2),(588,p 0x4a52)] [])
theorem t42966_ok : checkTreeNode 12 85 9 [4,2,0,5,0,1,8,0,0,7,3] [] [] t42966 = true := by
  decide +kernel
def t42965 : CertTree := (.dual 9998 [(833,p 0xbae992730839439c834618830c2),(1250,p 0x2689e39cc),(1250,p 0x264210),(834,p 0x4a52)] [])
theorem t42965_ok : checkTreeNode 12 85 9 [4,2,0,5,8,1,0,0,0,7,3] [] [] t42965 = true := by
  decide +kernel
def t42964 : CertTree := (.conflictDup 1 3 9 11)
theorem t42964_ok : checkTreeNode 12 85 9 [4,2,8,5,0,1,0,0,0,7,3] [] [] t42964 = true := by
  decide +kernel
def t42963 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42963_ok : checkTreeNode 12 85 9 [4,2,0,5,0,1,0,0,0,7,3] [8] [] t42963 = true := by
  decide +kernel
def t21620 : CertTree := (.dual 10002 [(1429,p 0xba241cc3cd24418820c2),(1428,p 0x113c739869218c6)] [])
theorem t21620_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,0,7,5,3] [] [] t21620 = true := by
  decide +kernel
def t21619 : CertTree := (.advance 9 11 t42988)
theorem t21619_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,7,0,5,3] [] [] t21619 = true := by
  dsimp only [t21619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42988_ok]
  decide +kernel
def t21618 : CertTree := (.conflictDup 5 7 9 11)
theorem t21618_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,7,0,0,5,3] [] [] t21618 = true := by
  decide +kernel
def t21617 : CertTree := (.conflictDup 4 6 9 11)
theorem t21617_ok : checkTreeNode 12 85 8 [4,2,0,0,7,1,0,0,0,5,3] [] [] t21617 = true := by
  decide +kernel
def t21616 : CertTree := (.advance 9 11 t42987)
theorem t21616_ok : checkTreeNode 12 85 8 [4,2,0,7,0,1,0,0,0,5,3] [] [] t21616 = true := by
  dsimp only [t21616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42987_ok]
  decide +kernel
def t21615 : CertTree := (.dual 10002 [(1429,p 0x175d120e61e68841842082102),(1428,p 0x1344f1ce61a2108)] [])
theorem t21615_ok : checkTreeNode 12 85 8 [4,2,7,0,0,1,0,0,0,5,3] [] [] t21615 = true := by
  decide +kernel
def t21614 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t21614_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,0,0,5,3] [7] [] t21614 = true := by
  decide +kernel
def t21613 : CertTree := (.branch false t42981 [(2,t42982),(3,t42983),(4,t42984),(6,t42985),(7,t42986)])
theorem t21613_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,0,5,7,3] [] [] t21613 = true := by
  dsimp only [t21613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42981_ok,t42982_ok,t42983_ok,t42984_ok,t42985_ok,t42986_ok]
  decide +kernel
def t21612 : CertTree := (.dual 10000 [(171,p 0x2e5a922d482e59cc4cf34618830c2),(342,p 0x2e5a922d482649cc44d24418820c2),(940,p 0x2e5a922d482241cc3cd24418820c2),(85,p 0x1729491e39cc3491c318818c2),(342,p 0xa528314a)] [])
theorem t21612_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,7,5,0,3] [] [] t21612 = true := by
  decide +kernel
def t21611 : CertTree := (.dual 9997 [(408,p 0x2e5a925cb41c5a0c4cf3c718830c2),(408,p 0x2e5a925c941c4a0c3cd24418820c2),(204,p 0x2e5a924c841c420c3cd24418820c2),(204,p 0x5cb52442103491c318818c2),(1837,p 0x5294)] [])
theorem t21611_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,7,0,5,0,3] [] [] t21611 = true := by
  decide +kernel
def t21610 : CertTree := (.dual 10001 [(430,p 0x2e5a925d72ce612728f34618830c2),(323,p 0x2e5a925d324e610728d34618820c2),(322,p 0x2e5a924cf1ce60e728d1c318818c2),(215,p 0x172d492678e73091c318818c2),(1613,p 0x5294)] [])
theorem t21610_ok : checkTreeNode 12 85 8 [4,2,0,0,7,1,0,0,5,0,3] [] [] t21610 = true := by
  decide +kernel
def t21609 : CertTree := (.branch false t42975 [(2,t42976),(4,t42977),(6,t42978),(7,t42979),(9,t42980)])
theorem t21609_ok : checkTreeNode 12 85 8 [4,2,0,7,0,1,0,0,5,0,3] [] [] t21609 = true := by
  dsimp only [t21609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42975_ok,t42976_ok,t42977_ok,t42978_ok,t42979_ok,t42980_ok]
  decide +kernel
def t21608 : CertTree := (.dual 101 [(1,p 0x2e5a925d528e62678c41862083102),(1,p 0x2e5a925d324e61e68a41842082102),(4,p 0x2e5a925d320e61e68a41842082102),(1,p 0x2e5a925d320e61e68841842082102),(6,p 0x2e5a924d120e61e68841842082102),(11,p 0x2e52924cf1ce61a2108)] [])
theorem t21608_ok : checkTreeNode 12 85 8 [4,2,7,0,0,1,0,0,5,0,3] [] [] t21608 = true := by
  decide +kernel
def t21607 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t21607_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,0,5,0,3] [7] [] t21607 = true := by
  decide +kernel
def t21606 : CertTree := (.branch false t42969 [(2,t42970),(3,t42971),(4,t42972),(6,t42973),(8,t42974)])
theorem t21606_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,5,0,7,3] [] [] t21606 = true := by
  dsimp only [t21606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42969_ok,t42970_ok,t42971_ok,t42972_ok,t42973_ok,t42974_ok]
  decide +kernel
def t21605 : CertTree := (.dual 10000 [(171,p 0x2e5a922d482e59cc4cf34618830c2),(342,p 0x2e5a922d482649cc44d24418820c2),(940,p 0x2e5a922d482241cc3cd24418820c2),(85,p 0x1729491e39cc3491c318818c2),(342,p 0xa528314a)] [])
theorem t21605_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,5,7,0,3] [] [] t21605 = true := by
  decide +kernel
def t21604 : CertTree := (.dual 9998 [(526,p 0x2eb96940b49c5a4c45134618828c2),(263,p 0x2eb96940949c4a4c44d24418820c2),(702,p 0xba64a503491c318818c2),(176,p 0x2e4a522c91c318818c2),(701,p 0xb5282108)] [])
theorem t21604_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,7,5,0,0,3] [] [] t21604 = true := by
  decide +kernel
def t21603 : CertTree := (.dual 10003 [(370,p 0x2eb9694172ce612729134618830c2),(371,p 0x2eb96941528e612728f34618830c2),(1111,p 0x5494a418c6),(2222,p 0x5294)] [])
theorem t21603_ok : checkTreeNode 12 85 8 [4,2,0,0,7,1,0,5,0,0,3] [] [] t21603 = true := by
  decide +kernel
def t21602 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2)] [])
theorem t21602_ok : checkTreeNode 12 85 8 [4,2,0,7,0,1,0,5,0,0,3] [] [] t21602 = true := by
  decide +kernel
def t21601 : CertTree := (.dual 10001 [(417,p 0x2eb96941324e62268c41862082102),(833,p 0x2eb96941120e61e68841842082102),(833,p 0x2e99294111ce61a2108),(834,p 0x5294)] [])
theorem t21601_ok : checkTreeNode 12 85 8 [4,2,7,0,0,1,0,5,0,0,3] [] [] t21601 = true := by
  decide +kernel
def t21600 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t21600_ok : checkTreeNode 12 85 8 [4,2,0,0,0,1,0,5,0,0,3] [7] [] t21600 = true := by
  decide +kernel
def t21599 : CertTree := (.branch false t42963 [(2,t42964),(4,t42965),(6,t42966),(7,t42967),(8,t42968)])
theorem t21599_ok : checkTreeNode 12 85 8 [4,2,0,5,0,1,0,0,0,7,3] [] [] t21599 = true := by
  dsimp only [t21599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42963_ok,t42964_ok,t42965_ok,t42966_ok,t42967_ok,t42968_ok]
  decide +kernel
def t21598 : CertTree := (.dual 10003 [(323,p 0x2e5a925d72ce62641483c618830c2),(322,p 0x2e5a925d120e61e314824418820c2),(645,p 0x2e5a9255120e61e314824418820c2)] [])
theorem t21598_ok : checkTreeNode 12 85 8 [4,2,0,5,0,1,0,0,7,0,3] [] [] t21598 = true := by
  decide +kernel
def t21597 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2)] [])
theorem t21597_ok : checkTreeNode 12 85 8 [4,2,0,5,0,1,0,7,0,0,3] [] [] t21597 = true := by
  decide +kernel
def t21596 : CertTree := (.dual 10002 [(238,p 0x2ebae5a0e2d062641483c718838c2),(357,p 0x2ebaa4a0e25061e394824418820c2),(357,p 0x2ebaa4a0e25061e314824418820c2),(358,p 0x2eba6420e21061e314824418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t21596_ok : checkTreeNode 12 85 8 [4,2,0,5,0,1,7,0,0,0,3] [] [] t21596 = true := by
  decide +kernel
def t21595 : CertTree := (.dual 9998 [(294,p 0x2ebaeb94730a39441c83c618830c2),(294,p 0x2ebaea92730939439c834618830c2),(294,p 0x175d344739839ca1c318818c2),(294,p 0x175d33c739839ca1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t21595_ok : checkTreeNode 12 85 8 [4,2,0,5,7,1,0,0,0,0,3] [] [] t21595 = true := by
  decide +kernel
def t21594 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t21594_ok : checkTreeNode 12 85 8 [4,2,7,5,0,1,0,0,0,0,3] [] [] t21594 = true := by
  decide +kernel
def t21593 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t21593_ok : checkTreeNode 12 85 8 [4,2,0,5,0,1,0,0,0,0,3] [7] [] t21593 = true := by
  decide +kernel
def t10447 : CertTree := (.branch false t21614 [(2,t21615),(3,t21616),(4,t21617),(6,t21618),(7,t21619),(8,t21620)])
theorem t10447_ok : checkTreeNode 12 85 7 [4,2,0,0,0,1,0,0,0,5,3] [] [] t10447 = true := by
  dsimp only [t10447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21614_ok,t21615_ok,t21616_ok,t21617_ok,t21618_ok,t21619_ok,t21620_ok]
  decide +kernel
def t10446 : CertTree := (.branch false t21607 [(2,t21608),(3,t21609),(4,t21610),(6,t21611),(7,t21612),(9,t21613)])
theorem t10446_ok : checkTreeNode 12 85 7 [4,2,0,0,0,1,0,0,5,0,3] [] [] t10446 = true := by
  dsimp only [t10446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21607_ok,t21608_ok,t21609_ok,t21610_ok,t21611_ok,t21612_ok,t21613_ok]
  decide +kernel
def t10445 : CertTree := (.branch false t21600 [(2,t21601),(3,t21602),(4,t21603),(6,t21604),(8,t21605),(9,t21606)])
theorem t10445_ok : checkTreeNode 12 85 7 [4,2,0,0,0,1,0,5,0,0,3] [] [] t10445 = true := by
  dsimp only [t10445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21600_ok,t21601_ok,t21602_ok,t21603_ok,t21604_ok,t21605_ok,t21606_ok]
  decide +kernel
def t10444 : CertTree := (.branch false t21593 [(2,t21594),(4,t21595),(6,t21596),(7,t21597),(8,t21598),(9,t21599)])
theorem t10444_ok : checkTreeNode 12 85 7 [4,2,0,5,0,1,0,0,0,0,3] [] [] t10444 = true := by
  dsimp only [t10444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21593_ok,t21594_ok,t21595_ok,t21596_ok,t21597_ok,t21598_ok,t21599_ok]
  decide +kernel
def t4251 : CertTree := (.advance 0 2 t10447)
theorem t4251_ok : checkTreeNode 12 85 6 [4,2,0,0,0,1,0,0,0,5,3] [] [] t4251 = true := by
  dsimp only [t4251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10447_ok]
  decide +kernel
def t4250 : CertTree := (.advance 0 2 t10446)
theorem t4250_ok : checkTreeNode 12 85 6 [4,2,0,0,0,1,0,0,5,0,3] [] [] t4250 = true := by
  dsimp only [t4250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10446_ok]
  decide +kernel
def t4249 : CertTree := (.advance 0 2 t10445)
theorem t4249_ok : checkTreeNode 12 85 6 [4,2,0,0,0,1,0,5,0,0,3] [] [] t4249 = true := by
  dsimp only [t4249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10445_ok]
  decide +kernel
def t4248 : CertTree := (.conflictDup 0 2 5 7)
theorem t4248_ok : checkTreeNode 12 85 6 [4,2,0,0,0,1,5,0,0,0,3] [] [] t4248 = true := by
  decide +kernel
def t4247 : CertTree := (.conflictDup 0 2 4 6)
theorem t4247_ok : checkTreeNode 12 85 6 [4,2,0,0,5,1,0,0,0,0,3] [] [] t4247 = true := by
  decide +kernel
def t4246 : CertTree := (.advance 0 2 t10444)
theorem t4246_ok : checkTreeNode 12 85 6 [4,2,0,5,0,1,0,0,0,0,3] [] [] t4246 = true := by
  dsimp only [t4246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10444_ok]
  decide +kernel
def t4245 : CertTree := (.dual 9999 [(357,p 0x5d75d324e62268c41862083102),(714,p 0x5d74d120e61a48841842082102),(715,p 0x175533c73986922106),(714,p 0x5d34cf1ce61a2108),(714,p 0x5d344f1ce61a2108),(357,p 0x4210)] [])
theorem t4245_ok : checkTreeNode 12 85 6 [4,2,5,0,0,1,0,0,0,0,3] [] [] t4245 = true := by
  decide +kernel
def t4244 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t4244_ok : checkTreeNode 12 85 6 [4,2,0,0,0,1,0,0,0,0,3] [5] [] t4244 = true := by
  decide +kernel
def t1500 : CertTree := (.dual 10000 [(156,p 0xb96a4975cb39899e68c310d),(469,p 0xb96a4974c939879e4883109),(156,p 0xb96a4974c939879a4883109),(157,p 0xb96a49744839879a4883109),(312,p 0xb96a4933c739879a4883107),(625,p 0xb96a4933c73986963863107)] [])
theorem t1500_ok : checkTreeNode 12 85 5 [0,2,0,0,0,1,0,0,4,0,3] [] [] t1500 = true := by
  decide +kernel
def t1499 : CertTree := (.dual 10004 [(233,p 0xbae5a505cb3989a268c310d),(116,p 0xbae5a504c939889a68c3109),(232,p 0xbae5a5044839889a4883109),(466,p 0xbae5a5044839879a4883109),(232,p 0xbae5a5044839879a4883107),(233,p 0xba64a504473986923863107),(930,p 0x14a505)] [])
theorem t1499_ok : checkTreeNode 12 85 5 [0,2,0,0,0,1,0,4,0,0,3] [] [] t1499 = true := by
  decide +kernel
def t1498 : CertTree := (.dual 10001 [(1786,p 0xbae992838841879a4883107),(357,p 0xbae89083884187923863107),(714,p 0x2d4a084205)] [])
theorem t1498_ok : checkTreeNode 12 85 5 [0,2,0,0,0,1,4,0,0,0,3] [] [] t1498 = true := by
  decide +kernel
def t1497 : CertTree := (.dual 10003 [(179,p 0xbaebae49cc24e51e68c310d),(357,p 0xbaebaa49cc24e51e68c310d),(893,p 0xbae9a239cc1ce51a3863107),(178,p 0x5d74cf1ce6163863107),(179,p 0x174c84203863105),(714,p 0x2d4a108405)] [])
theorem t1497_ok : checkTreeNode 12 85 5 [0,2,0,0,4,1,0,0,0,0,3] [] [] t1497 = true := by
  decide +kernel
def t1496 : CertTree := (.dual 10002 [(278,p 0xbaebae59cc44829068c310d),(555,p 0xbaeba241cc3c72904883109),(556,p 0xbaeaa241cc3c62904883109),(1111,p 0x14a505)] [])
theorem t1496_ok : checkTreeNode 12 85 5 [0,2,0,4,0,1,0,0,0,0,3] [] [] t1496 = true := by
  decide +kernel
def t1495 : CertTree := (.dual 10002 [(357,p 0xbaeba641cc3cd14830a4109),(357,p 0xbaeba641cc3cd1483084109),(357,p 0xbae9a641cc3cb1483084109),(358,p 0xbae9a641cc3c91083084109),(1071,p 0x5d344739c6884207),(357,p 0x174d11ce70a5287)] [])
theorem t1495_ok : checkTreeNode 12 85 5 [0,2,4,0,0,1,0,0,0,0,3] [] [] t1495 = true := by
  decide +kernel
def t1494 : CertTree := (.branch false t4244 [(2,t4245),(3,t4246),(4,t4247),(6,t4248),(7,t4249),(8,t4250),(9,t4251)])
theorem t1494_ok : checkTreeNode 12 85 5 [4,2,0,0,0,1,0,0,0,0,3] [] [] t1494 = true := by
  dsimp only [t1494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4244_ok,t4245_ok,t4246_ok,t4247_ok,t4248_ok,t4249_ok,t4250_ok,t4251_ok]
  decide +kernel
end Pure12L85
