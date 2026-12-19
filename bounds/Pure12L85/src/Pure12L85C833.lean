import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211040 : CertTree := (.conflictDup 0 3 7 11)
theorem t211040_ok : checkTreeNode 12 85 18 [1,9,17,5,8,3,12,7,14,4,2] [] [] t211040 = true := by
  decide +kernel
def t211039 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211039_ok : checkTreeNode 12 85 18 [1,9,0,5,8,3,12,7,14,4,2] [17] [] t211039 = true := by
  decide +kernel
def t210630 : CertTree := (.conflictDup 4 7 8 11)
theorem t210630_ok : checkTreeNode 12 85 17 [1,7,11,15,10,3,9,5,16,4,2] [] [] t210630 = true := by
  decide +kernel
def t210629 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210629_ok : checkTreeNode 12 85 17 [1,7,11,15,10,3,9,5,0,4,2] [16] [] t210629 = true := by
  decide +kernel
def t210628 : CertTree := (.branch false t211039 [(2,t211040)])
theorem t210628_ok : checkTreeNode 12 85 17 [1,9,0,5,8,3,12,7,14,4,2] [] [] t210628 = true := by
  dsimp only [t210628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211039_ok,t211040_ok]
  decide +kernel
def t209463 : CertTree := (.conflictDup 3 5 8 11)
theorem t209463_ok : checkTreeNode 12 85 16 [1,7,0,11,10,3,9,5,15,4,2] [] [] t209463 = true := by
  decide +kernel
def t209462 : CertTree := (.conflictDup 1 3 4 7)
theorem t209462_ok : checkTreeNode 12 85 16 [1,7,15,11,10,3,9,5,0,4,2] [] [] t209462 = true := by
  decide +kernel
def t209461 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209461_ok : checkTreeNode 12 85 16 [1,7,0,11,10,3,9,5,0,4,2] [15] [] t209461 = true := by
  decide +kernel
def t209460 : CertTree := (.conflictDup 0 3 8 10)
theorem t209460_ok : checkTreeNode 12 85 16 [1,7,11,0,10,3,9,5,15,4,2] [] [] t209460 = true := by
  decide +kernel
def t209459 : CertTree := (.branch false t210629 [(8,t210630)])
theorem t209459_ok : checkTreeNode 12 85 16 [1,7,11,15,10,3,9,5,0,4,2] [] [] t209459 = true := by
  dsimp only [t209459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210629_ok,t210630_ok]
  decide +kernel
def t209458 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209458_ok : checkTreeNode 12 85 16 [1,7,11,0,10,3,9,5,0,4,2] [15] [] t209458 = true := by
  decide +kernel
def t209457 : CertTree := (.conflictDup 2 4 8 11)
theorem t209457_ok : checkTreeNode 12 85 16 [1,7,11,10,13,3,9,5,15,4,2] [] [] t209457 = true := by
  decide +kernel
def t209456 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209456_ok : checkTreeNode 12 85 16 [1,7,11,10,13,3,9,5,0,4,2] [15] [] t209456 = true := by
  decide +kernel
def t209451 : CertTree := (.advance 3 6 t210628)
theorem t209451_ok : checkTreeNode 12 85 16 [1,9,0,5,8,3,12,7,14,4,2] [] [] t209451 = true := by
  dsimp only [t209451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210628_ok]
  decide +kernel
def t205592 : CertTree := (.branch false t209461 [(2,t209462),(8,t209463)])
theorem t205592_ok : checkTreeNode 12 85 15 [1,7,0,11,10,3,9,5,0,4,2] [] [] t205592 = true := by
  dsimp only [t205592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209461_ok,t209462_ok,t209463_ok]
  decide +kernel
def t205591 : CertTree := (.branch false t209458 [(3,t209459),(8,t209460)])
theorem t205591_ok : checkTreeNode 12 85 15 [1,7,11,0,10,3,9,5,0,4,2] [] [] t205591 = true := by
  dsimp only [t205591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209458_ok,t209459_ok,t209460_ok]
  decide +kernel
def t205590 : CertTree := (.branch false t209456 [(8,t209457)])
theorem t205590_ok : checkTreeNode 12 85 15 [1,7,11,10,13,3,9,5,0,4,2] [] [] t205590 = true := by
  dsimp only [t205590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209456_ok,t209457_ok]
  decide +kernel
def t205589 : CertTree := (.conflictDup 3 5 8 11)
theorem t205589_ok : checkTreeNode 12 85 15 [1,7,0,11,9,3,10,5,14,4,2] [] [] t205589 = true := by
  decide +kernel
def t205588 : CertTree := (.conflictDup 0 3 4 7)
theorem t205588_ok : checkTreeNode 12 85 15 [1,7,14,11,9,3,10,5,0,4,2] [] [] t205588 = true := by
  decide +kernel
def t205587 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205587_ok : checkTreeNode 12 85 15 [1,7,0,11,9,3,10,5,0,4,2] [14] [] t205587 = true := by
  decide +kernel
def t205569 : CertTree := (.conflictDup 4 6 7 9)
theorem t205569_ok : checkTreeNode 12 85 15 [1,8,0,5,14,3,12,10,7,4,2] [] [] t205569 = true := by
  decide +kernel
def t205568 : CertTree := (.conflictDup 0 3 7 11)
theorem t205568_ok : checkTreeNode 12 85 15 [1,8,14,5,0,3,12,10,7,4,2] [] [] t205568 = true := by
  decide +kernel
def t205567 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205567_ok : checkTreeNode 12 85 15 [1,8,0,5,0,3,12,10,7,4,2] [14] [] t205567 = true := by
  decide +kernel
def t205566 : CertTree := (.advance 5 7 t209451)
theorem t205566_ok : checkTreeNode 12 85 15 [1,9,0,5,8,3,12,7,14,4,2] [] [] t205566 = true := by
  dsimp only [t205566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209451_ok]
  decide +kernel
def t205565 : CertTree := (.conflictDup 2 4 6 8)
theorem t205565_ok : checkTreeNode 12 85 15 [1,9,14,5,8,3,12,7,0,4,2] [] [] t205565 = true := by
  decide +kernel
def t205564 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205564_ok : checkTreeNode 12 85 15 [1,9,0,5,8,3,12,7,0,4,2] [14] [] t205564 = true := by
  decide +kernel
def t195419 : CertTree := (.conflictDup 2 4 8 11)
theorem t195419_ok : checkTreeNode 12 85 14 [1,9,7,12,8,3,0,5,13,4,2] [] [] t195419 = true := by
  decide +kernel
def t195418 : CertTree := (.conflictDup 1 3 5 7)
theorem t195418_ok : checkTreeNode 12 85 14 [1,9,7,12,8,3,13,5,0,4,2] [] [] t195418 = true := by
  decide +kernel
def t195417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195417_ok : checkTreeNode 12 85 14 [1,9,7,12,8,3,0,5,0,4,2] [13] [] t195417 = true := by
  decide +kernel
def t195416 : CertTree := (.advance 6 8 t205592)
theorem t195416_ok : checkTreeNode 12 85 14 [1,7,0,11,10,3,9,5,0,4,2] [] [] t195416 = true := by
  dsimp only [t195416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205592_ok]
  decide +kernel
def t195415 : CertTree := (.advance 6 8 t205591)
theorem t195415_ok : checkTreeNode 12 85 14 [1,7,11,0,10,3,9,5,0,4,2] [] [] t195415 = true := by
  dsimp only [t195415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205591_ok]
  decide +kernel
def t195414 : CertTree := (.conflictDup 0 3 8 11)
theorem t195414_ok : checkTreeNode 12 85 14 [1,7,11,10,0,3,9,5,13,4,2] [] [] t195414 = true := by
  decide +kernel
def t195413 : CertTree := (.advance 6 8 t205590)
theorem t195413_ok : checkTreeNode 12 85 14 [1,7,11,10,13,3,9,5,0,4,2] [] [] t195413 = true := by
  dsimp only [t195413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205590_ok]
  decide +kernel
def t195412 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195412_ok : checkTreeNode 12 85 14 [1,7,11,10,0,3,9,5,0,4,2] [13] [] t195412 = true := by
  decide +kernel
def t195411 : CertTree := (.branch false t205587 [(2,t205588),(8,t205589)])
theorem t195411_ok : checkTreeNode 12 85 14 [1,7,0,11,9,3,10,5,0,4,2] [] [] t195411 = true := by
  dsimp only [t195411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205587_ok,t205588_ok,t205589_ok]
  decide +kernel
def t195410 : CertTree := (.conflictDup 5 8 8 11)
theorem t195410_ok : checkTreeNode 12 85 14 [1,7,10,0,9,3,11,5,13,4,2] [] [] t195410 = true := by
  decide +kernel
def t195409 : CertTree := (.conflictDup 2 4 4 7)
theorem t195409_ok : checkTreeNode 12 85 14 [1,7,10,13,9,3,11,5,0,4,2] [] [] t195409 = true := by
  decide +kernel
def t195408 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195408_ok : checkTreeNode 12 85 14 [1,7,10,0,9,3,11,5,0,4,2] [13] [] t195408 = true := by
  decide +kernel
def t195407 : CertTree := (.conflictDup 1 3 8 10)
theorem t195407_ok : checkTreeNode 12 85 14 [1,7,10,11,9,3,0,5,13,4,2] [] [] t195407 = true := by
  decide +kernel
def t195406 : CertTree := (.conflictDup 0 3 6 8)
theorem t195406_ok : checkTreeNode 12 85 14 [1,7,10,11,9,3,13,5,0,4,2] [] [] t195406 = true := by
  decide +kernel
def t195405 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195405_ok : checkTreeNode 12 85 14 [1,7,10,11,9,3,0,5,0,4,2] [13] [] t195405 = true := by
  decide +kernel
def t195357 : CertTree := (.branch false t205567 [(2,t205568),(4,t205569)])
theorem t195357_ok : checkTreeNode 12 85 14 [1,8,0,5,0,3,12,10,7,4,2] [] [] t195357 = true := by
  dsimp only [t195357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205567_ok,t205568_ok,t205569_ok]
  decide +kernel
def t195356 : CertTree := (.conflictDup 2 4 8 10)
theorem t195356_ok : checkTreeNode 12 85 14 [1,9,12,5,0,3,8,7,13,4,2] [] [] t195356 = true := by
  decide +kernel
def t195355 : CertTree := (.conflictDup 3 5 5 8)
theorem t195355_ok : checkTreeNode 12 85 14 [1,9,12,5,13,3,8,7,0,4,2] [] [] t195355 = true := by
  decide +kernel
def t195354 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195354_ok : checkTreeNode 12 85 14 [1,9,12,5,0,3,8,7,0,4,2] [13] [] t195354 = true := by
  decide +kernel
def t195353 : CertTree := (.branch false t205564 [(2,t205565),(8,t205566)])
theorem t195353_ok : checkTreeNode 12 85 14 [1,9,0,5,8,3,12,7,0,4,2] [] [] t195353 = true := by
  dsimp only [t195353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205564_ok,t205565_ok,t205566_ok]
  decide +kernel
def t174643 : CertTree := (.conflictDup 1 3 8 10)
theorem t174643_ok : checkTreeNode 12 85 13 [1,9,7,0,8,3,0,5,12,4,2] [] [] t174643 = true := by
  decide +kernel
def t174642 : CertTree := (.conflictDup 0 3 6 8)
theorem t174642_ok : checkTreeNode 12 85 13 [1,9,7,0,8,3,12,5,0,4,2] [] [] t174642 = true := by
  decide +kernel
def t174641 : CertTree := (.branch false t195417 [(6,t195418),(8,t195419)])
theorem t174641_ok : checkTreeNode 12 85 13 [1,9,7,12,8,3,0,5,0,4,2] [] [] t174641 = true := by
  dsimp only [t174641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195417_ok,t195418_ok,t195419_ok]
  decide +kernel
def t174640 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174640_ok : checkTreeNode 12 85 13 [1,9,7,0,8,3,0,5,0,4,2] [12] [] t174640 = true := by
  decide +kernel
def t174639 : CertTree := (.conflictDup 1 3 8 10)
theorem t174639_ok : checkTreeNode 12 85 13 [1,9,7,8,11,3,0,5,12,4,2] [] [] t174639 = true := by
  decide +kernel
def t174638 : CertTree := (.conflictDup 0 3 6 8)
theorem t174638_ok : checkTreeNode 12 85 13 [1,9,7,8,11,3,12,5,0,4,2] [] [] t174638 = true := by
  decide +kernel
def t174637 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174637_ok : checkTreeNode 12 85 13 [1,9,7,8,11,3,0,5,0,4,2] [12] [] t174637 = true := by
  decide +kernel
def t174636 : CertTree := (.conflictDup 2 4 8 11)
theorem t174636_ok : checkTreeNode 12 85 13 [1,8,7,11,10,3,0,5,12,4,2] [] [] t174636 = true := by
  decide +kernel
def t174635 : CertTree := (.conflictDup 1 3 5 7)
theorem t174635_ok : checkTreeNode 12 85 13 [1,8,7,11,10,3,12,5,0,4,2] [] [] t174635 = true := by
  decide +kernel
def t174634 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174634_ok : checkTreeNode 12 85 13 [1,8,7,11,10,3,0,5,0,4,2] [12] [] t174634 = true := by
  decide +kernel
def t174633 : CertTree := (.conflictDup 0 3 8 10)
theorem t174633_ok : checkTreeNode 12 85 13 [1,8,7,10,11,3,0,5,12,4,2] [] [] t174633 = true := by
  decide +kernel
def t174632 : CertTree := (.conflictDup 2 4 6 8)
theorem t174632_ok : checkTreeNode 12 85 13 [1,8,7,10,11,3,12,5,0,4,2] [] [] t174632 = true := by
  decide +kernel
def t174631 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174631_ok : checkTreeNode 12 85 13 [1,8,7,10,11,3,0,5,0,4,2] [12] [] t174631 = true := by
  decide +kernel
def t174630 : CertTree := (.advance 4 6 t195416)
theorem t174630_ok : checkTreeNode 12 85 13 [1,7,0,11,10,3,9,5,0,4,2] [] [] t174630 = true := by
  dsimp only [t174630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195416_ok]
  decide +kernel
def t174629 : CertTree := (.advance 4 6 t195415)
theorem t174629_ok : checkTreeNode 12 85 13 [1,7,11,0,10,3,9,5,0,4,2] [] [] t174629 = true := by
  dsimp only [t174629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195415_ok]
  decide +kernel
def t174628 : CertTree := (.branch false t195412 [(4,t195413),(8,t195414)])
theorem t174628_ok : checkTreeNode 12 85 13 [1,7,11,10,0,3,9,5,0,4,2] [] [] t174628 = true := by
  dsimp only [t174628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195412_ok,t195413_ok,t195414_ok]
  decide +kernel
def t174627 : CertTree := (.advance 5 7 t195411)
theorem t174627_ok : checkTreeNode 12 85 13 [1,7,0,11,9,3,10,5,0,4,2] [] [] t174627 = true := by
  dsimp only [t174627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195411_ok]
  decide +kernel
def t174626 : CertTree := (.branch false t195408 [(3,t195409),(8,t195410)])
theorem t174626_ok : checkTreeNode 12 85 13 [1,7,10,0,9,3,11,5,0,4,2] [] [] t174626 = true := by
  dsimp only [t174626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195408_ok,t195409_ok,t195410_ok]
  decide +kernel
def t174625 : CertTree := (.branch false t195405 [(6,t195406),(8,t195407)])
theorem t174625_ok : checkTreeNode 12 85 13 [1,7,10,11,9,3,0,5,0,4,2] [] [] t174625 = true := by
  dsimp only [t174625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195405_ok,t195406_ok,t195407_ok]
  decide +kernel
def t174624 : CertTree := (.conflictDup 5 8 8 11)
theorem t174624_ok : checkTreeNode 12 85 13 [1,7,0,9,11,3,10,5,12,4,2] [] [] t174624 = true := by
  decide +kernel
def t174623 : CertTree := (.conflictDup 0 4 4 8)
theorem t174623_ok : checkTreeNode 12 85 13 [1,7,12,9,11,3,10,5,0,4,2] [] [] t174623 = true := by
  decide +kernel
def t174622 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t174622_ok : checkTreeNode 12 85 13 [1,7,0,9,11,3,10,5,0,4,2] [12] [] t174622 = true := by
  decide +kernel
def t174621 : CertTree := (.conflictDup 0 3 8 11)
theorem t174621_ok : checkTreeNode 12 85 13 [1,7,10,9,11,3,0,5,12,4,2] [] [] t174621 = true := by
  decide +kernel
def t174620 : CertTree := (.conflictDup 1 3 6 8)
theorem t174620_ok : checkTreeNode 12 85 13 [1,7,10,9,11,3,12,5,0,4,2] [] [] t174620 = true := by
  decide +kernel
def t174619 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174619_ok : checkTreeNode 12 85 13 [1,7,10,9,11,3,0,5,0,4,2] [12] [] t174619 = true := by
  decide +kernel
def t174618 : CertTree := (.conflictDup 5 8 8 11)
theorem t174618_ok : checkTreeNode 12 85 13 [1,7,9,0,11,3,10,5,12,4,2] [] [] t174618 = true := by
  decide +kernel
def t174617 : CertTree := (.conflictDup 0 4 4 8)
theorem t174617_ok : checkTreeNode 12 85 13 [1,7,9,12,11,3,10,5,0,4,2] [] [] t174617 = true := by
  decide +kernel
def t174616 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t174616_ok : checkTreeNode 12 85 13 [1,7,9,0,11,3,10,5,0,4,2] [12] [] t174616 = true := by
  decide +kernel
def t174615 : CertTree := (.conflictDup 5 8 8 11)
theorem t174615_ok : checkTreeNode 12 85 13 [1,7,9,11,0,3,10,5,12,4,2] [] [] t174615 = true := by
  decide +kernel
def t174614 : CertTree := (.conflictDup 4 6 6 8)
theorem t174614_ok : checkTreeNode 12 85 13 [1,7,9,11,12,3,10,5,0,4,2] [] [] t174614 = true := by
  decide +kernel
def t174613 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t174613_ok : checkTreeNode 12 85 13 [1,7,9,11,0,3,10,5,0,4,2] [12] [] t174613 = true := by
  decide +kernel
def t174612 : CertTree := (.conflictDup 1 3 8 10)
theorem t174612_ok : checkTreeNode 12 85 13 [1,7,9,11,10,3,0,5,12,4,2] [] [] t174612 = true := by
  decide +kernel
def t174611 : CertTree := (.conflictDup 0 3 6 8)
theorem t174611_ok : checkTreeNode 12 85 13 [1,7,9,11,10,3,12,5,0,4,2] [] [] t174611 = true := by
  decide +kernel
def t174610 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174610_ok : checkTreeNode 12 85 13 [1,7,9,11,10,3,0,5,0,4,2] [12] [] t174610 = true := by
  decide +kernel
def t174609 : CertTree := (.conflictDup 1 3 8 10)
theorem t174609_ok : checkTreeNode 12 85 13 [1,7,9,10,11,3,0,5,12,4,2] [] [] t174609 = true := by
  decide +kernel
def t174608 : CertTree := (.conflictDup 0 3 6 8)
theorem t174608_ok : checkTreeNode 12 85 13 [1,7,9,10,11,3,12,5,0,4,2] [] [] t174608 = true := by
  decide +kernel
def t174607 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174607_ok : checkTreeNode 12 85 13 [1,7,9,10,11,3,0,5,0,4,2] [12] [] t174607 = true := by
  decide +kernel
def t174527 : CertTree := (.advance 8 11 t195357)
theorem t174527_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,12,10,7,4,2] [] [] t174527 = true := by
  dsimp only [t174527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195357_ok]
  decide +kernel
def t174526 : CertTree := (.conflictDup 3 5 7 9)
theorem t174526_ok : checkTreeNode 12 85 13 [1,8,0,5,12,3,0,10,7,4,2] [] [] t174526 = true := by
  decide +kernel
def t174525 : CertTree := (.conflictDup 0 3 7 10)
theorem t174525_ok : checkTreeNode 12 85 13 [1,8,12,5,0,3,0,10,7,4,2] [] [] t174525 = true := by
  decide +kernel
def t174524 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t174524_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,0,10,7,4,2] [12] [] t174524 = true := by
  decide +kernel
def t174523 : CertTree := (.conflictDup 1 4 7 10)
theorem t174523_ok : checkTreeNode 12 85 13 [1,8,10,5,0,3,0,12,7,4,2] [] [] t174523 = true := by
  decide +kernel
def t174522 : CertTree := (.conflictDup 2 4 5 7)
theorem t174522_ok : checkTreeNode 12 85 13 [1,8,10,5,0,3,12,0,7,4,2] [] [] t174522 = true := by
  decide +kernel
def t174521 : CertTree := (.conflictDup 2 4 4 6)
theorem t174521_ok : checkTreeNode 12 85 13 [1,8,10,5,12,3,0,0,7,4,2] [] [] t174521 = true := by
  decide +kernel
def t174520 : CertTree := (.dual 48 [(2,p 0x2eb9273111ca40c51852882942),(1,p 0xba641cc3c62902946),(2,p 0x5d120e61e3148),(3,p 0x4511ce61a2948),(1,p 0x44739c294a)] [])
theorem t174520_ok : checkTreeNode 12 85 13 [1,8,10,5,0,3,0,0,7,4,2] [12] [] t174520 = true := by
  decide +kernel
def t174519 : CertTree := (.conflictDup 5 8 8 11)
theorem t174519_ok : checkTreeNode 12 85 13 [1,9,0,5,0,3,8,7,12,4,2] [] [] t174519 = true := by
  decide +kernel
def t174518 : CertTree := (.conflictDup 4 6 6 8)
theorem t174518_ok : checkTreeNode 12 85 13 [1,9,0,5,12,3,8,7,0,4,2] [] [] t174518 = true := by
  decide +kernel
def t174517 : CertTree := (.branch false t195354 [(4,t195355),(8,t195356)])
theorem t174517_ok : checkTreeNode 12 85 13 [1,9,12,5,0,3,8,7,0,4,2] [] [] t174517 = true := by
  dsimp only [t174517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195354_ok,t195355_ok,t195356_ok]
  decide +kernel
def t174516 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174516_ok : checkTreeNode 12 85 13 [1,9,0,5,0,3,8,7,0,4,2] [12] [] t174516 = true := by
  decide +kernel
def t174515 : CertTree := (.conflictDup 3 6 8 10)
theorem t174515_ok : checkTreeNode 12 85 13 [1,9,0,5,8,3,0,7,12,4,2] [] [] t174515 = true := by
  decide +kernel
def t174514 : CertTree := (.advance 3 5 t195353)
theorem t174514_ok : checkTreeNode 12 85 13 [1,9,0,5,8,3,12,7,0,4,2] [] [] t174514 = true := by
  dsimp only [t174514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195353_ok]
  decide +kernel
def t174513 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t174513_ok : checkTreeNode 12 85 13 [1,9,12,5,8,3,0,7,0,4,2] [] [] t174513 = true := by
  decide +kernel
def t174512 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174512_ok : checkTreeNode 12 85 13 [1,9,0,5,8,3,0,7,0,4,2] [12] [] t174512 = true := by
  decide +kernel
def t174511 : CertTree := (.conflictDup 3 5 8 10)
theorem t174511_ok : checkTreeNode 12 85 13 [1,8,0,5,11,3,10,7,12,4,2] [] [] t174511 = true := by
  decide +kernel
def t174510 : CertTree := (.conflictDup 2 4 6 8)
theorem t174510_ok : checkTreeNode 12 85 13 [1,8,12,5,11,3,10,7,0,4,2] [] [] t174510 = true := by
  decide +kernel
def t174509 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t174509_ok : checkTreeNode 12 85 13 [1,8,0,5,11,3,10,7,0,4,2] [12] [] t174509 = true := by
  decide +kernel
def t140906 : CertTree := (.branch false t174640 [(3,t174641),(6,t174642),(8,t174643)])
theorem t140906_ok : checkTreeNode 12 85 12 [1,9,7,0,8,3,0,5,0,4,2] [] [] t140906 = true := by
  dsimp only [t140906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174640_ok,t174641_ok,t174642_ok,t174643_ok]
  decide +kernel
def t140905 : CertTree := (.conflictDup 0 3 8 11)
theorem t140905_ok : checkTreeNode 12 85 12 [1,9,7,8,0,3,0,5,11,4,2] [] [] t140905 = true := by
  decide +kernel
def t140904 : CertTree := (.conflictDup 1 3 6 8)
theorem t140904_ok : checkTreeNode 12 85 12 [1,9,7,8,0,3,11,5,0,4,2] [] [] t140904 = true := by
  decide +kernel
def t140903 : CertTree := (.branch false t174637 [(6,t174638),(8,t174639)])
theorem t140903_ok : checkTreeNode 12 85 12 [1,9,7,8,11,3,0,5,0,4,2] [] [] t140903 = true := by
  dsimp only [t140903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174637_ok,t174638_ok,t174639_ok]
  decide +kernel
def t140902 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140902_ok : checkTreeNode 12 85 12 [1,9,7,8,0,3,0,5,0,4,2] [11] [] t140902 = true := by
  decide +kernel
def t140901 : CertTree := (.conflictDup 1 3 8 10)
theorem t140901_ok : checkTreeNode 12 85 12 [1,8,7,0,10,3,0,5,11,4,2] [] [] t140901 = true := by
  decide +kernel
def t140900 : CertTree := (.conflictDup 0 3 6 8)
theorem t140900_ok : checkTreeNode 12 85 12 [1,8,7,0,10,3,11,5,0,4,2] [] [] t140900 = true := by
  decide +kernel
def t140899 : CertTree := (.branch false t174634 [(6,t174635),(8,t174636)])
theorem t140899_ok : checkTreeNode 12 85 12 [1,8,7,11,10,3,0,5,0,4,2] [] [] t140899 = true := by
  dsimp only [t140899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174634_ok,t174635_ok,t174636_ok]
  decide +kernel
def t140898 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140898_ok : checkTreeNode 12 85 12 [1,8,7,0,10,3,0,5,0,4,2] [11] [] t140898 = true := by
  decide +kernel
def t140897 : CertTree := (.conflictDup 2 4 8 11)
theorem t140897_ok : checkTreeNode 12 85 12 [1,8,7,10,0,3,0,5,11,4,2] [] [] t140897 = true := by
  decide +kernel
def t140896 : CertTree := (.conflictDup 0 3 6 8)
theorem t140896_ok : checkTreeNode 12 85 12 [1,8,7,10,0,3,11,5,0,4,2] [] [] t140896 = true := by
  decide +kernel
def t140895 : CertTree := (.branch false t174631 [(6,t174632),(8,t174633)])
theorem t140895_ok : checkTreeNode 12 85 12 [1,8,7,10,11,3,0,5,0,4,2] [] [] t140895 = true := by
  dsimp only [t140895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174631_ok,t174632_ok,t174633_ok]
  decide +kernel
def t140894 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140894_ok : checkTreeNode 12 85 12 [1,8,7,10,0,3,0,5,0,4,2] [11] [] t140894 = true := by
  decide +kernel
def t140893 : CertTree := (.conflictDup 5 8 8 11)
theorem t140893_ok : checkTreeNode 12 85 12 [1,7,0,0,10,3,9,5,11,4,2] [] [] t140893 = true := by
  decide +kernel
def t140892 : CertTree := (.advance 5 7 t174630)
theorem t140892_ok : checkTreeNode 12 85 12 [1,7,0,11,10,3,9,5,0,4,2] [] [] t140892 = true := by
  dsimp only [t140892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174630_ok]
  decide +kernel
def t140891 : CertTree := (.advance 5 7 t174629)
theorem t140891_ok : checkTreeNode 12 85 12 [1,7,11,0,10,3,9,5,0,4,2] [] [] t140891 = true := by
  dsimp only [t140891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174629_ok]
  decide +kernel
def t140890 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t140890_ok : checkTreeNode 12 85 12 [1,7,0,0,10,3,9,5,0,4,2] [11] [] t140890 = true := by
  decide +kernel
def t140889 : CertTree := (.conflictDup 5 8 8 11)
theorem t140889_ok : checkTreeNode 12 85 12 [1,7,0,10,0,3,9,5,11,4,2] [] [] t140889 = true := by
  decide +kernel
def t140888 : CertTree := (.conflictDup 4 6 6 8)
theorem t140888_ok : checkTreeNode 12 85 12 [1,7,0,10,11,3,9,5,0,4,2] [] [] t140888 = true := by
  decide +kernel
def t140887 : CertTree := (.advance 5 7 t174628)
theorem t140887_ok : checkTreeNode 12 85 12 [1,7,11,10,0,3,9,5,0,4,2] [] [] t140887 = true := by
  dsimp only [t140887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174628_ok]
  decide +kernel
def t140886 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140886_ok : checkTreeNode 12 85 12 [1,7,0,10,0,3,9,5,0,4,2] [11] [] t140886 = true := by
  decide +kernel
def t140885 : CertTree := (.conflictDup 6 8 8 10)
theorem t140885_ok : checkTreeNode 12 85 12 [1,7,0,0,9,3,10,5,11,4,2] [] [] t140885 = true := by
  decide +kernel
def t140884 : CertTree := (.advance 4 6 t174627)
theorem t140884_ok : checkTreeNode 12 85 12 [1,7,0,11,9,3,10,5,0,4,2] [] [] t140884 = true := by
  dsimp only [t140884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174627_ok]
  decide +kernel
def t140883 : CertTree := (.conflictDup 1 3 5 8)
theorem t140883_ok : checkTreeNode 12 85 12 [1,7,11,0,9,3,10,5,0,4,2] [] [] t140883 = true := by
  decide +kernel
def t140882 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t140882_ok : checkTreeNode 12 85 12 [1,7,0,0,9,3,10,5,0,4,2] [11] [] t140882 = true := by
  decide +kernel
def t140881 : CertTree := (.conflictDup 3 6 7 11)
theorem t140881_ok : checkTreeNode 12 85 12 [1,7,0,10,9,3,0,5,11,4,2] [] [] t140881 = true := by
  decide +kernel
def t140880 : CertTree := (.conflictDup 3 5 5 8)
theorem t140880_ok : checkTreeNode 12 85 12 [1,7,0,10,9,3,11,5,0,4,2] [] [] t140880 = true := by
  decide +kernel
def t140879 : CertTree := (.conflictDup 0 3 3 5)
theorem t140879_ok : checkTreeNode 12 85 12 [1,7,11,10,9,3,0,5,0,4,2] [] [] t140879 = true := by
  decide +kernel
def t140878 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140878_ok : checkTreeNode 12 85 12 [1,7,0,10,9,3,0,5,0,4,2] [11] [] t140878 = true := by
  decide +kernel
def t140877 : CertTree := (.conflictDup 1 3 8 11)
theorem t140877_ok : checkTreeNode 12 85 12 [1,7,10,0,9,3,0,5,11,4,2] [] [] t140877 = true := by
  decide +kernel
def t140876 : CertTree := (.advance 4 6 t174626)
theorem t140876_ok : checkTreeNode 12 85 12 [1,7,10,0,9,3,11,5,0,4,2] [] [] t140876 = true := by
  dsimp only [t140876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174626_ok]
  decide +kernel
def t140875 : CertTree := (.advance 4 6 t174625)
theorem t140875_ok : checkTreeNode 12 85 12 [1,7,10,11,9,3,0,5,0,4,2] [] [] t140875 = true := by
  dsimp only [t140875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174625_ok]
  decide +kernel
def t140874 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140874_ok : checkTreeNode 12 85 12 [1,7,10,0,9,3,0,5,0,4,2] [11] [] t140874 = true := by
  decide +kernel
def t140873 : CertTree := (.conflictDup 6 8 8 10)
theorem t140873_ok : checkTreeNode 12 85 12 [1,7,0,9,0,3,10,5,11,4,2] [] [] t140873 = true := by
  decide +kernel
def t140872 : CertTree := (.branch false t174622 [(2,t174623),(8,t174624)])
theorem t140872_ok : checkTreeNode 12 85 12 [1,7,0,9,11,3,10,5,0,4,2] [] [] t140872 = true := by
  dsimp only [t140872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174622_ok,t174623_ok,t174624_ok]
  decide +kernel
def t140871 : CertTree := (.conflictDup 1 3 5 8)
theorem t140871_ok : checkTreeNode 12 85 12 [1,7,11,9,0,3,10,5,0,4,2] [] [] t140871 = true := by
  decide +kernel
def t140870 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140870_ok : checkTreeNode 12 85 12 [1,7,0,9,0,3,10,5,0,4,2] [11] [] t140870 = true := by
  decide +kernel
def t140869 : CertTree := (.conflictDup 3 6 7 11)
theorem t140869_ok : checkTreeNode 12 85 12 [1,7,0,9,10,3,0,5,11,4,2] [] [] t140869 = true := by
  decide +kernel
def t140868 : CertTree := (.conflictDup 3 5 5 8)
theorem t140868_ok : checkTreeNode 12 85 12 [1,7,0,9,10,3,11,5,0,4,2] [] [] t140868 = true := by
  decide +kernel
def t140867 : CertTree := (.conflictDup 0 3 3 5)
theorem t140867_ok : checkTreeNode 12 85 12 [1,7,11,9,10,3,0,5,0,4,2] [] [] t140867 = true := by
  decide +kernel
def t140866 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140866_ok : checkTreeNode 12 85 12 [1,7,0,9,10,3,0,5,0,4,2] [11] [] t140866 = true := by
  decide +kernel
def t140865 : CertTree := (.conflictDup 1 3 8 11)
theorem t140865_ok : checkTreeNode 12 85 12 [1,7,10,9,0,3,0,5,11,4,2] [] [] t140865 = true := by
  decide +kernel
def t140864 : CertTree := (.conflictDup 2 4 5 8)
theorem t140864_ok : checkTreeNode 12 85 12 [1,7,10,9,0,3,11,5,0,4,2] [] [] t140864 = true := by
  decide +kernel
def t140863 : CertTree := (.branch false t174619 [(6,t174620),(8,t174621)])
theorem t140863_ok : checkTreeNode 12 85 12 [1,7,10,9,11,3,0,5,0,4,2] [] [] t140863 = true := by
  dsimp only [t140863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174619_ok,t174620_ok,t174621_ok]
  decide +kernel
def t140862 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140862_ok : checkTreeNode 12 85 12 [1,7,10,9,0,3,0,5,0,4,2] [11] [] t140862 = true := by
  decide +kernel
def t140861 : CertTree := (.conflictDup 0 3 8 11)
theorem t140861_ok : checkTreeNode 12 85 12 [1,7,9,0,0,3,10,5,11,4,2] [] [] t140861 = true := by
  decide +kernel
def t140860 : CertTree := (.branch false t174616 [(3,t174617),(8,t174618)])
theorem t140860_ok : checkTreeNode 12 85 12 [1,7,9,0,11,3,10,5,0,4,2] [] [] t140860 = true := by
  dsimp only [t140860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174616_ok,t174617_ok,t174618_ok]
  decide +kernel
def t140859 : CertTree := (.branch false t174613 [(4,t174614),(8,t174615)])
theorem t140859_ok : checkTreeNode 12 85 12 [1,7,9,11,0,3,10,5,0,4,2] [] [] t140859 = true := by
  dsimp only [t140859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174613_ok,t174614_ok,t174615_ok]
  decide +kernel
def t140858 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t140858_ok : checkTreeNode 12 85 12 [1,7,9,0,0,3,10,5,0,4,2] [11] [] t140858 = true := by
  decide +kernel
def t140857 : CertTree := (.conflictDup 0 3 8 11)
theorem t140857_ok : checkTreeNode 12 85 12 [1,7,9,0,10,3,0,5,11,4,2] [] [] t140857 = true := by
  decide +kernel
def t140856 : CertTree := (.conflictDup 1 3 6 8)
theorem t140856_ok : checkTreeNode 12 85 12 [1,7,9,0,10,3,11,5,0,4,2] [] [] t140856 = true := by
  decide +kernel
def t140855 : CertTree := (.branch false t174610 [(6,t174611),(8,t174612)])
theorem t140855_ok : checkTreeNode 12 85 12 [1,7,9,11,10,3,0,5,0,4,2] [] [] t140855 = true := by
  dsimp only [t140855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174610_ok,t174611_ok,t174612_ok]
  decide +kernel
def t140854 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140854_ok : checkTreeNode 12 85 12 [1,7,9,0,10,3,0,5,0,4,2] [11] [] t140854 = true := by
  decide +kernel
def t140853 : CertTree := (.conflictDup 0 3 8 11)
theorem t140853_ok : checkTreeNode 12 85 12 [1,7,9,10,0,3,0,5,11,4,2] [] [] t140853 = true := by
  decide +kernel
def t140852 : CertTree := (.conflictDup 1 3 6 8)
theorem t140852_ok : checkTreeNode 12 85 12 [1,7,9,10,0,3,11,5,0,4,2] [] [] t140852 = true := by
  decide +kernel
def t140851 : CertTree := (.branch false t174607 [(6,t174608),(8,t174609)])
theorem t140851_ok : checkTreeNode 12 85 12 [1,7,9,10,11,3,0,5,0,4,2] [] [] t140851 = true := by
  dsimp only [t140851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174607_ok,t174608_ok,t174609_ok]
  decide +kernel
def t140850 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140850_ok : checkTreeNode 12 85 12 [1,7,9,10,0,3,0,5,0,4,2] [11] [] t140850 = true := by
  decide +kernel
def t140777 : CertTree := (.branch false t174524 [(2,t174525),(4,t174526),(6,t174527)])
theorem t140777_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,0,10,7,4,2] [] [] t140777 = true := by
  dsimp only [t140777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174524_ok,t174525_ok,t174526_ok,t174527_ok]
  decide +kernel
def t140776 : CertTree := (.branch false t174520 [(4,t174521),(6,t174522),(7,t174523)])
theorem t140776_ok : checkTreeNode 12 85 12 [1,8,10,5,0,3,0,0,7,4,2] [] [] t140776 = true := by
  dsimp only [t140776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174520_ok,t174521_ok,t174522_ok,t174523_ok]
  decide +kernel
def t140775 : CertTree := (.branch false t174516 [(2,t174517),(4,t174518),(8,t174519)])
theorem t140775_ok : checkTreeNode 12 85 12 [1,9,0,5,0,3,8,7,0,4,2] [] [] t140775 = true := by
  dsimp only [t140775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174516_ok,t174517_ok,t174518_ok,t174519_ok]
  decide +kernel
def t140774 : CertTree := (.branch false t174512 [(2,t174513),(6,t174514),(8,t174515)])
theorem t140774_ok : checkTreeNode 12 85 12 [1,9,0,5,8,3,0,7,0,4,2] [] [] t140774 = true := by
  dsimp only [t140774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174512_ok,t174513_ok,t174514_ok,t174515_ok]
  decide +kernel
def t140773 : CertTree := (.conflictDup 1 3 8 11)
theorem t140773_ok : checkTreeNode 12 85 12 [1,9,8,5,0,3,0,7,11,4,2] [] [] t140773 = true := by
  decide +kernel
def t140772 : CertTree := (.conflictDup 0 3 6 8)
theorem t140772_ok : checkTreeNode 12 85 12 [1,9,8,5,0,3,11,7,0,4,2] [] [] t140772 = true := by
  decide +kernel
def t140771 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t140771_ok : checkTreeNode 12 85 12 [1,9,8,5,11,3,0,7,0,4,2] [] [] t140771 = true := by
  decide +kernel
def t140770 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140770_ok : checkTreeNode 12 85 12 [1,9,8,5,0,3,0,7,0,4,2] [11] [] t140770 = true := by
  decide +kernel
def t140769 : CertTree := (.conflictDup 5 7 8 10)
theorem t140769_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,11,7,10,4,2] [] [] t140769 = true := by
  decide +kernel
def t140768 : CertTree := (.conflictDup 3 5 8 11)
theorem t140768_ok : checkTreeNode 12 85 12 [1,8,0,5,11,3,0,7,10,4,2] [] [] t140768 = true := by
  decide +kernel
def t140767 : CertTree := (.conflictDup 2 4 8 11)
theorem t140767_ok : checkTreeNode 12 85 12 [1,8,11,5,0,3,0,7,10,4,2] [] [] t140767 = true := by
  decide +kernel
def t140766 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140766_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,0,7,10,4,2] [11] [] t140766 = true := by
  decide +kernel
def t140765 : CertTree := (.conflictDup 6 8 8 11)
theorem t140765_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,10,7,11,4,2] [] [] t140765 = true := by
  decide +kernel
def t140764 : CertTree := (.branch false t174509 [(2,t174510),(8,t174511)])
theorem t140764_ok : checkTreeNode 12 85 12 [1,8,0,5,11,3,10,7,0,4,2] [] [] t140764 = true := by
  dsimp only [t140764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174509_ok,t174510_ok,t174511_ok]
  decide +kernel
def t140763 : CertTree := (.conflictDup 0 3 5 8)
theorem t140763_ok : checkTreeNode 12 85 12 [1,8,11,5,0,3,10,7,0,4,2] [] [] t140763 = true := by
  decide +kernel
def t140762 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140762_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,10,7,0,4,2] [11] [] t140762 = true := by
  decide +kernel
def t140761 : CertTree := (.conflictDup 3 5 8 10)
theorem t140761_ok : checkTreeNode 12 85 12 [1,8,0,5,10,3,0,7,11,4,2] [] [] t140761 = true := by
  decide +kernel
def t140760 : CertTree := (.conflictDup 3 6 6 8)
theorem t140760_ok : checkTreeNode 12 85 12 [1,8,0,5,10,3,11,7,0,4,2] [] [] t140760 = true := by
  decide +kernel
def t140759 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t140759_ok : checkTreeNode 12 85 12 [1,8,11,5,10,3,0,7,0,4,2] [] [] t140759 = true := by
  decide +kernel
def t140758 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140758_ok : checkTreeNode 12 85 12 [1,8,0,5,10,3,0,7,0,4,2] [11] [] t140758 = true := by
  decide +kernel
def t140757 : CertTree := (.conflictDup 2 4 8 10)
theorem t140757_ok : checkTreeNode 12 85 12 [1,8,10,5,0,3,0,7,11,4,2] [] [] t140757 = true := by
  decide +kernel
def t140756 : CertTree := (.conflictDup 1 3 6 8)
theorem t140756_ok : checkTreeNode 12 85 12 [1,8,10,5,0,3,11,7,0,4,2] [] [] t140756 = true := by
  decide +kernel
def t140755 : CertTree := (.conflictDup 0 3 3 6)
theorem t140755_ok : checkTreeNode 12 85 12 [1,8,10,5,11,3,0,7,0,4,2] [] [] t140755 = true := by
  decide +kernel
def t140754 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140754_ok : checkTreeNode 12 85 12 [1,8,10,5,0,3,0,7,0,4,2] [11] [] t140754 = true := by
  decide +kernel
def t101992 : CertTree := (.conflictDup 6 8 8 10)
theorem t101992_ok : checkTreeNode 12 85 11 [1,0,7,0,8,3,9,5,10,4,2] [] [] t101992 = true := by
  decide +kernel
def t101991 : CertTree := (.conflictDup 2 4 5 8)
theorem t101991_ok : checkTreeNode 12 85 11 [1,0,7,10,8,3,9,5,0,4,2] [] [] t101991 = true := by
  decide +kernel
def t101990 : CertTree := (.conflictDup 1 3 5 8)
theorem t101990_ok : checkTreeNode 12 85 11 [1,10,7,0,8,3,9,5,0,4,2] [] [] t101990 = true := by
  decide +kernel
def t101989 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t101989_ok : checkTreeNode 12 85 11 [1,0,7,0,8,3,9,5,0,4,2] [10] [] t101989 = true := by
  decide +kernel
def t101988 : CertTree := (.advance 4 6 t140906)
theorem t101988_ok : checkTreeNode 12 85 11 [1,9,7,0,8,3,0,5,0,4,2] [] [] t101988 = true := by
  dsimp only [t101988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140906_ok]
  decide +kernel
def t101987 : CertTree := (.conflictDup 6 8 8 10)
theorem t101987_ok : checkTreeNode 12 85 11 [1,0,7,8,0,3,9,5,10,4,2] [] [] t101987 = true := by
  decide +kernel
def t101986 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t101986_ok : checkTreeNode 12 85 11 [1,0,7,8,10,3,9,5,0,4,2] [] [] t101986 = true := by
  decide +kernel
def t101985 : CertTree := (.conflictDup 1 3 5 8)
theorem t101985_ok : checkTreeNode 12 85 11 [1,10,7,8,0,3,9,5,0,4,2] [] [] t101985 = true := by
  decide +kernel
def t101984 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101984_ok : checkTreeNode 12 85 11 [1,0,7,8,0,3,9,5,0,4,2] [10] [] t101984 = true := by
  decide +kernel
def t101983 : CertTree := (.branch false t140902 [(4,t140903),(6,t140904),(8,t140905)])
theorem t101983_ok : checkTreeNode 12 85 11 [1,9,7,8,0,3,0,5,0,4,2] [] [] t101983 = true := by
  dsimp only [t101983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140902_ok,t140903_ok,t140904_ok,t140905_ok]
  decide +kernel
def t101982 : CertTree := (.conflictDup 0 3 8 11)
theorem t101982_ok : checkTreeNode 12 85 11 [1,8,7,0,0,3,0,5,10,4,2] [] [] t101982 = true := by
  decide +kernel
def t101981 : CertTree := (.conflictDup 1 3 6 8)
theorem t101981_ok : checkTreeNode 12 85 11 [1,8,7,0,0,3,10,5,0,4,2] [] [] t101981 = true := by
  decide +kernel
def t101980 : CertTree := (.branch false t140898 [(3,t140899),(6,t140900),(8,t140901)])
theorem t101980_ok : checkTreeNode 12 85 11 [1,8,7,0,10,3,0,5,0,4,2] [] [] t101980 = true := by
  dsimp only [t101980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140898_ok,t140899_ok,t140900_ok,t140901_ok]
  decide +kernel
def t101979 : CertTree := (.branch false t140894 [(4,t140895),(6,t140896),(8,t140897)])
theorem t101979_ok : checkTreeNode 12 85 11 [1,8,7,10,0,3,0,5,0,4,2] [] [] t101979 = true := by
  dsimp only [t101979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140894_ok,t140895_ok,t140896_ok,t140897_ok]
  decide +kernel
def t101978 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t101978_ok : checkTreeNode 12 85 11 [1,8,7,0,0,3,0,5,0,4,2] [10] [] t101978 = true := by
  decide +kernel
def t101977 : CertTree := (.conflictDup 6 8 8 10)
theorem t101977_ok : checkTreeNode 12 85 11 [1,7,0,0,0,3,9,5,10,4,2] [] [] t101977 = true := by
  decide +kernel
def t101976 : CertTree := (.branch false t140890 [(2,t140891),(3,t140892),(8,t140893)])
theorem t101976_ok : checkTreeNode 12 85 11 [1,7,0,0,10,3,9,5,0,4,2] [] [] t101976 = true := by
  dsimp only [t101976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140890_ok,t140891_ok,t140892_ok,t140893_ok]
  decide +kernel
def t101975 : CertTree := (.branch false t140886 [(2,t140887),(4,t140888),(8,t140889)])
theorem t101975_ok : checkTreeNode 12 85 11 [1,7,0,10,0,3,9,5,0,4,2] [] [] t101975 = true := by
  dsimp only [t101975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140886_ok,t140887_ok,t140888_ok,t140889_ok]
  decide +kernel
def t101974 : CertTree := (.conflictDup 1 3 5 8)
theorem t101974_ok : checkTreeNode 12 85 11 [1,7,10,0,0,3,9,5,0,4,2] [] [] t101974 = true := by
  decide +kernel
def t101973 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t101973_ok : checkTreeNode 12 85 11 [1,7,0,0,0,3,9,5,0,4,2] [10] [] t101973 = true := by
  decide +kernel
def t101972 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t101972_ok : checkTreeNode 12 85 11 [1,7,0,0,9,3,0,5,10,4,2] [] [] t101972 = true := by
  decide +kernel
def t101971 : CertTree := (.branch false t140882 [(2,t140883),(3,t140884),(8,t140885)])
theorem t101971_ok : checkTreeNode 12 85 11 [1,7,0,0,9,3,10,5,0,4,2] [] [] t101971 = true := by
  dsimp only [t101971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140882_ok,t140883_ok,t140884_ok,t140885_ok]
  decide +kernel
def t101970 : CertTree := (.branch false t140878 [(2,t140879),(6,t140880),(8,t140881)])
theorem t101970_ok : checkTreeNode 12 85 11 [1,7,0,10,9,3,0,5,0,4,2] [] [] t101970 = true := by
  dsimp only [t101970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140878_ok,t140879_ok,t140880_ok,t140881_ok]
  decide +kernel
def t101969 : CertTree := (.branch false t140874 [(3,t140875),(6,t140876),(8,t140877)])
theorem t101969_ok : checkTreeNode 12 85 11 [1,7,10,0,9,3,0,5,0,4,2] [] [] t101969 = true := by
  dsimp only [t101969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140874_ok,t140875_ok,t140876_ok,t140877_ok]
  decide +kernel
def t101968 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t101968_ok : checkTreeNode 12 85 11 [1,7,0,0,9,3,0,5,0,4,2] [10] [] t101968 = true := by
  decide +kernel
def t101967 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t101967_ok : checkTreeNode 12 85 11 [1,7,0,9,0,3,0,5,10,4,2] [] [] t101967 = true := by
  decide +kernel
def t101966 : CertTree := (.branch false t140870 [(2,t140871),(4,t140872),(8,t140873)])
theorem t101966_ok : checkTreeNode 12 85 11 [1,7,0,9,0,3,10,5,0,4,2] [] [] t101966 = true := by
  dsimp only [t101966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140870_ok,t140871_ok,t140872_ok,t140873_ok]
  decide +kernel
def t101965 : CertTree := (.branch false t140866 [(2,t140867),(6,t140868),(8,t140869)])
theorem t101965_ok : checkTreeNode 12 85 11 [1,7,0,9,10,3,0,5,0,4,2] [] [] t101965 = true := by
  dsimp only [t101965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140866_ok,t140867_ok,t140868_ok,t140869_ok]
  decide +kernel
def t101964 : CertTree := (.branch false t140862 [(4,t140863),(6,t140864),(8,t140865)])
theorem t101964_ok : checkTreeNode 12 85 11 [1,7,10,9,0,3,0,5,0,4,2] [] [] t101964 = true := by
  dsimp only [t101964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140862_ok,t140863_ok,t140864_ok,t140865_ok]
  decide +kernel
def t101963 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101963_ok : checkTreeNode 12 85 11 [1,7,0,9,0,3,0,5,0,4,2] [10] [] t101963 = true := by
  decide +kernel
def t101962 : CertTree := (.conflictDup 1 3 8 11)
theorem t101962_ok : checkTreeNode 12 85 11 [1,7,9,0,0,3,0,5,10,4,2] [] [] t101962 = true := by
  decide +kernel
def t101961 : CertTree := (.branch false t140858 [(3,t140859),(4,t140860),(8,t140861)])
theorem t101961_ok : checkTreeNode 12 85 11 [1,7,9,0,0,3,10,5,0,4,2] [] [] t101961 = true := by
  dsimp only [t101961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140858_ok,t140859_ok,t140860_ok,t140861_ok]
  decide +kernel
def t101960 : CertTree := (.branch false t140854 [(3,t140855),(6,t140856),(8,t140857)])
theorem t101960_ok : checkTreeNode 12 85 11 [1,7,9,0,10,3,0,5,0,4,2] [] [] t101960 = true := by
  dsimp only [t101960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140854_ok,t140855_ok,t140856_ok,t140857_ok]
  decide +kernel
def t101959 : CertTree := (.branch false t140850 [(4,t140851),(6,t140852),(8,t140853)])
theorem t101959_ok : checkTreeNode 12 85 11 [1,7,9,10,0,3,0,5,0,4,2] [] [] t101959 = true := by
  dsimp only [t101959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140850_ok,t140851_ok,t140852_ok,t140853_ok]
  decide +kernel
def t101958 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t101958_ok : checkTreeNode 12 85 11 [1,7,9,0,0,3,0,5,0,4,2] [10] [] t101958 = true := by
  decide +kernel
def t101893 : CertTree := (.advance 8 10 t140777)
theorem t101893_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,0,10,7,4,2] [] [] t101893 = true := by
  dsimp only [t101893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140777_ok]
  decide +kernel
def t101892 : CertTree := (.conflictDup 5 7 8 11)
theorem t101892_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,10,0,7,4,2] [] [] t101892 = true := by
  decide +kernel
def t101891 : CertTree := (.conflictDup 4 6 8 11)
theorem t101891_ok : checkTreeNode 12 85 11 [1,8,0,5,10,3,0,0,7,4,2] [] [] t101891 = true := by
  decide +kernel
def t101890 : CertTree := (.advance 8 10 t140776)
theorem t101890_ok : checkTreeNode 12 85 11 [1,8,10,5,0,3,0,0,7,4,2] [] [] t101890 = true := by
  dsimp only [t101890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140776_ok]
  decide +kernel
def t101889 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t101889_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,0,0,7,4,2] [10] [] t101889 = true := by
  decide +kernel
def t101888 : CertTree := (.conflictDup 2 4 8 10)
theorem t101888_ok : checkTreeNode 12 85 11 [1,0,9,5,0,3,8,7,10,4,2] [] [] t101888 = true := by
  decide +kernel
def t101887 : CertTree := (.conflictDup 3 5 6 8)
theorem t101887_ok : checkTreeNode 12 85 11 [1,0,9,5,10,3,8,7,0,4,2] [] [] t101887 = true := by
  decide +kernel
def t101886 : CertTree := (.conflictDup 0 2 5 7)
theorem t101886_ok : checkTreeNode 12 85 11 [1,10,9,5,0,3,8,7,0,4,2] [] [] t101886 = true := by
  decide +kernel
def t101885 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101885_ok : checkTreeNode 12 85 11 [1,0,9,5,0,3,8,7,0,4,2] [10] [] t101885 = true := by
  decide +kernel
def t101884 : CertTree := (.advance 5 7 t140775)
theorem t101884_ok : checkTreeNode 12 85 11 [1,9,0,5,0,3,8,7,0,4,2] [] [] t101884 = true := by
  dsimp only [t101884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140775_ok]
  decide +kernel
def t101883 : CertTree := (.advance 4 6 t140774)
theorem t101883_ok : checkTreeNode 12 85 11 [1,9,0,5,8,3,0,7,0,4,2] [] [] t101883 = true := by
  dsimp only [t101883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140774_ok]
  decide +kernel
def t101882 : CertTree := (.conflictDup 6 8 8 11)
theorem t101882_ok : checkTreeNode 12 85 11 [1,0,8,5,0,3,9,7,10,4,2] [] [] t101882 = true := by
  decide +kernel
def t101881 : CertTree := (.conflictDup 2 4 4 6)
theorem t101881_ok : checkTreeNode 12 85 11 [1,0,8,5,10,3,9,7,0,4,2] [] [] t101881 = true := by
  decide +kernel
def t101880 : CertTree := (.conflictDup 0 3 5 8)
theorem t101880_ok : checkTreeNode 12 85 11 [1,10,8,5,0,3,9,7,0,4,2] [] [] t101880 = true := by
  decide +kernel
def t101879 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101879_ok : checkTreeNode 12 85 11 [1,0,8,5,0,3,9,7,0,4,2] [10] [] t101879 = true := by
  decide +kernel
def t101878 : CertTree := (.branch false t140770 [(4,t140771),(6,t140772),(8,t140773)])
theorem t101878_ok : checkTreeNode 12 85 11 [1,9,8,5,0,3,0,7,0,4,2] [] [] t101878 = true := by
  dsimp only [t101878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140770_ok,t140771_ok,t140772_ok,t140773_ok]
  decide +kernel
def t101877 : CertTree := (.branch false t140766 [(2,t140767),(4,t140768),(6,t140769)])
theorem t101877_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,0,7,10,4,2] [] [] t101877 = true := by
  dsimp only [t101877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140766_ok,t140767_ok,t140768_ok,t140769_ok]
  decide +kernel
def t101876 : CertTree := (.branch false t140762 [(2,t140763),(4,t140764),(8,t140765)])
theorem t101876_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,10,7,0,4,2] [] [] t101876 = true := by
  dsimp only [t101876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140762_ok,t140763_ok,t140764_ok,t140765_ok]
  decide +kernel
def t101875 : CertTree := (.branch false t140758 [(2,t140759),(6,t140760),(8,t140761)])
theorem t101875_ok : checkTreeNode 12 85 11 [1,8,0,5,10,3,0,7,0,4,2] [] [] t101875 = true := by
  dsimp only [t101875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140758_ok,t140759_ok,t140760_ok,t140761_ok]
  decide +kernel
def t101874 : CertTree := (.branch false t140754 [(4,t140755),(6,t140756),(8,t140757)])
theorem t101874_ok : checkTreeNode 12 85 11 [1,8,10,5,0,3,0,7,0,4,2] [] [] t101874 = true := by
  dsimp only [t101874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140754_ok,t140755_ok,t140756_ok,t140757_ok]
  decide +kernel
def t101873 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101873_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,0,7,0,4,2] [10] [] t101873 = true := by
  decide +kernel
def t63981 : CertTree := (.conflictDup 6 8 8 10)
theorem t63981_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,8,5,9,4,2] [] [] t63981 = true := by
  decide +kernel
def t63980 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t63980_ok : checkTreeNode 12 85 10 [1,0,7,0,9,3,8,5,0,4,2] [] [] t63980 = true := by
  decide +kernel
def t63979 : CertTree := (.conflictDup 2 4 5 8)
theorem t63979_ok : checkTreeNode 12 85 10 [1,0,7,9,0,3,8,5,0,4,2] [] [] t63979 = true := by
  decide +kernel
def t63978 : CertTree := (.conflictDup 1 3 5 8)
theorem t63978_ok : checkTreeNode 12 85 10 [1,9,7,0,0,3,8,5,0,4,2] [] [] t63978 = true := by
  decide +kernel
def t63977 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63977_ok : checkTreeNode 12 85 10 [1,0,7,0,0,3,8,5,0,4,2] [9] [] t63977 = true := by
  decide +kernel
def t63976 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t63976_ok : checkTreeNode 12 85 10 [1,0,7,0,8,3,0,5,9,4,2] [] [] t63976 = true := by
  decide +kernel
def t63975 : CertTree := (.branch false t101989 [(1,t101990),(3,t101991),(8,t101992)])
theorem t63975_ok : checkTreeNode 12 85 10 [1,0,7,0,8,3,9,5,0,4,2] [] [] t63975 = true := by
  dsimp only [t63975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101989_ok,t101990_ok,t101991_ok,t101992_ok]
  decide +kernel
def t63974 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t63974_ok : checkTreeNode 12 85 10 [1,0,7,9,8,3,0,5,0,4,2] [] [] t63974 = true := by
  decide +kernel
def t63973 : CertTree := (.advance 0 2 t101988)
theorem t63973_ok : checkTreeNode 12 85 10 [1,9,7,0,8,3,0,5,0,4,2] [] [] t63973 = true := by
  dsimp only [t63973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101988_ok]
  decide +kernel
def t63972 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63972_ok : checkTreeNode 12 85 10 [1,0,7,0,8,3,0,5,0,4,2] [9] [] t63972 = true := by
  decide +kernel
def t63971 : CertTree := (.conflictDup 2 4 8 11)
theorem t63971_ok : checkTreeNode 12 85 10 [1,0,7,8,0,3,0,5,9,4,2] [] [] t63971 = true := by
  decide +kernel
def t63970 : CertTree := (.branch false t101984 [(1,t101985),(4,t101986),(8,t101987)])
theorem t63970_ok : checkTreeNode 12 85 10 [1,0,7,8,0,3,9,5,0,4,2] [] [] t63970 = true := by
  dsimp only [t63970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101984_ok,t101985_ok,t101986_ok,t101987_ok]
  decide +kernel
def t63969 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t63969_ok : checkTreeNode 12 85 10 [1,0,7,8,9,3,0,5,0,4,2] [] [] t63969 = true := by
  decide +kernel
def t63968 : CertTree := (.advance 0 2 t101983)
theorem t63968_ok : checkTreeNode 12 85 10 [1,9,7,8,0,3,0,5,0,4,2] [] [] t63968 = true := by
  dsimp only [t63968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101983_ok]
  decide +kernel
def t63967 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63967_ok : checkTreeNode 12 85 10 [1,0,7,8,0,3,0,5,0,4,2] [9] [] t63967 = true := by
  decide +kernel
def t63966 : CertTree := (.branch false t101978 [(3,t101979),(4,t101980),(6,t101981),(8,t101982)])
theorem t63966_ok : checkTreeNode 12 85 10 [1,8,7,0,0,3,0,5,0,4,2] [] [] t63966 = true := by
  dsimp only [t63966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101978_ok,t101979_ok,t101980_ok,t101981_ok,t101982_ok]
  decide +kernel
def t63965 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t63965_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,0,5,9,4,2] [] [] t63965 = true := by
  decide +kernel
def t63964 : CertTree := (.branch false t101973 [(2,t101974),(3,t101975),(4,t101976),(8,t101977)])
theorem t63964_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,9,5,0,4,2] [] [] t63964 = true := by
  dsimp only [t63964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101973_ok,t101974_ok,t101975_ok,t101976_ok,t101977_ok]
  decide +kernel
def t63963 : CertTree := (.branch false t101968 [(2,t101969),(3,t101970),(6,t101971),(8,t101972)])
theorem t63963_ok : checkTreeNode 12 85 10 [1,7,0,0,9,3,0,5,0,4,2] [] [] t63963 = true := by
  dsimp only [t63963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101968_ok,t101969_ok,t101970_ok,t101971_ok,t101972_ok]
  decide +kernel
def t63962 : CertTree := (.branch false t101963 [(2,t101964),(4,t101965),(6,t101966),(8,t101967)])
theorem t63962_ok : checkTreeNode 12 85 10 [1,7,0,9,0,3,0,5,0,4,2] [] [] t63962 = true := by
  dsimp only [t63962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101963_ok,t101964_ok,t101965_ok,t101966_ok,t101967_ok]
  decide +kernel
def t63961 : CertTree := (.branch false t101958 [(3,t101959),(4,t101960),(6,t101961),(8,t101962)])
theorem t63961_ok : checkTreeNode 12 85 10 [1,7,9,0,0,3,0,5,0,4,2] [] [] t63961 = true := by
  dsimp only [t63961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101958_ok,t101959_ok,t101960_ok,t101961_ok,t101962_ok]
  decide +kernel
def t63960 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t63960_ok : checkTreeNode 12 85 10 [1,7,0,0,0,3,0,5,0,4,2] [9] [] t63960 = true := by
  decide +kernel
def t63929 : CertTree := (.branch false t101889 [(2,t101890),(4,t101891),(6,t101892),(7,t101893)])
theorem t63929_ok : checkTreeNode 12 85 10 [1,8,0,5,0,3,0,0,7,4,2] [] [] t63929 = true := by
  dsimp only [t63929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101889_ok,t101890_ok,t101891_ok,t101892_ok,t101893_ok]
  decide +kernel
def t63928 : CertTree := (.conflictDup 6 8 8 11)
theorem t63928_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,8,7,9,4,2] [] [] t63928 = true := by
  decide +kernel
def t63927 : CertTree := (.dual 9999 [(597,p 0x2e5a502d2716930b49489a3082),(149,p 0xb96940949c38e1882),(1194,p 0x38a1082)] [])
theorem t63927_ok : checkTreeNode 12 85 10 [1,0,0,5,9,3,8,7,0,4,2] [] [] t63927 = true := by
  decide +kernel
def t63926 : CertTree := (.branch false t101885 [(1,t101886),(4,t101887),(8,t101888)])
theorem t63926_ok : checkTreeNode 12 85 10 [1,0,9,5,0,3,8,7,0,4,2] [] [] t63926 = true := by
  dsimp only [t63926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101885_ok,t101886_ok,t101887_ok,t101888_ok]
  decide +kernel
def t63925 : CertTree := (.advance 0 2 t101884)
theorem t63925_ok : checkTreeNode 12 85 10 [1,9,0,5,0,3,8,7,0,4,2] [] [] t63925 = true := by
  dsimp only [t63925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101884_ok]
  decide +kernel
def t63924 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t63924_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,8,7,0,4,2] [9] [] t63924 = true := by
  decide +kernel
def t63923 : CertTree := (.conflictDup 3 5 8 10)
theorem t63923_ok : checkTreeNode 12 85 10 [1,0,0,5,8,3,0,7,9,4,2] [] [] t63923 = true := by
  decide +kernel
def t63922 : CertTree := (.conflictDup 3 6 6 8)
theorem t63922_ok : checkTreeNode 12 85 10 [1,0,0,5,8,3,9,7,0,4,2] [] [] t63922 = true := by
  decide +kernel
def t63921 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t63921_ok : checkTreeNode 12 85 10 [1,0,9,5,8,3,0,7,0,4,2] [] [] t63921 = true := by
  decide +kernel
def t63920 : CertTree := (.advance 0 2 t101883)
theorem t63920_ok : checkTreeNode 12 85 10 [1,9,0,5,8,3,0,7,0,4,2] [] [] t63920 = true := by
  dsimp only [t63920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101883_ok]
  decide +kernel
def t63919 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t63919_ok : checkTreeNode 12 85 10 [1,0,0,5,8,3,0,7,0,4,2] [9] [] t63919 = true := by
  decide +kernel
def t63918 : CertTree := (.conflictDup 2 4 8 10)
theorem t63918_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,0,7,9,4,2] [] [] t63918 = true := by
  decide +kernel
def t63917 : CertTree := (.branch false t101879 [(1,t101880),(4,t101881),(8,t101882)])
theorem t63917_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,9,7,0,4,2] [] [] t63917 = true := by
  dsimp only [t63917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101879_ok,t101880_ok,t101881_ok,t101882_ok]
  decide +kernel
def t63916 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t63916_ok : checkTreeNode 12 85 10 [1,0,8,5,9,3,0,7,0,4,2] [] [] t63916 = true := by
  decide +kernel
def t63915 : CertTree := (.advance 0 2 t101878)
theorem t63915_ok : checkTreeNode 12 85 10 [1,9,8,5,0,3,0,7,0,4,2] [] [] t63915 = true := by
  dsimp only [t63915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101878_ok]
  decide +kernel
def t63914 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63914_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,0,7,0,4,2] [9] [] t63914 = true := by
  decide +kernel
def t63913 : CertTree := (.branch false t101873 [(2,t101874),(4,t101875),(6,t101876),(8,t101877)])
theorem t63913_ok : checkTreeNode 12 85 10 [1,8,0,5,0,3,0,7,0,4,2] [] [] t63913 = true := by
  dsimp only [t63913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101873_ok,t101874_ok,t101875_ok,t101876_ok,t101877_ok]
  decide +kernel
def t34140 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t34140_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,0,5,8,4,2] [] [] t34140 = true := by
  decide +kernel
def t34139 : CertTree := (.branch false t63977 [(1,t63978),(3,t63979),(4,t63980),(8,t63981)])
theorem t34139_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,8,5,0,4,2] [] [] t34139 = true := by
  dsimp only [t34139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63977_ok,t63978_ok,t63979_ok,t63980_ok,t63981_ok]
  decide +kernel
def t34138 : CertTree := (.branch false t63972 [(1,t63973),(3,t63974),(6,t63975),(8,t63976)])
theorem t34138_ok : checkTreeNode 12 85 9 [1,0,7,0,8,3,0,5,0,4,2] [] [] t34138 = true := by
  dsimp only [t34138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63972_ok,t63973_ok,t63974_ok,t63975_ok,t63976_ok]
  decide +kernel
def t34137 : CertTree := (.branch false t63967 [(1,t63968),(4,t63969),(6,t63970),(8,t63971)])
theorem t34137_ok : checkTreeNode 12 85 9 [1,0,7,8,0,3,0,5,0,4,2] [] [] t34137 = true := by
  dsimp only [t34137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63967_ok,t63968_ok,t63969_ok,t63970_ok,t63971_ok]
  decide +kernel
def t34136 : CertTree := (.advance 0 2 t63966)
theorem t34136_ok : checkTreeNode 12 85 9 [1,8,7,0,0,3,0,5,0,4,2] [] [] t34136 = true := by
  dsimp only [t34136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63966_ok]
  decide +kernel
def t34135 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34135_ok : checkTreeNode 12 85 9 [1,0,7,0,0,3,0,5,0,4,2] [8] [] t34135 = true := by
  decide +kernel
def t34134 : CertTree := (.branch false t63960 [(2,t63961),(3,t63962),(4,t63963),(6,t63964),(8,t63965)])
theorem t34134_ok : checkTreeNode 12 85 9 [1,7,0,0,0,3,0,5,0,4,2] [] [] t34134 = true := by
  dsimp only [t34134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63960_ok,t63961_ok,t63962_ok,t63963_ok,t63964_ok,t63965_ok]
  decide +kernel
def t34128 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t34128_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,0,8,7,4,2] [] [] t34128 = true := by
  decide +kernel
def t34127 : CertTree := (.conflictDup 5 7 8 10)
theorem t34127_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,8,0,7,4,2] [] [] t34127 = true := by
  decide +kernel
def t34126 : CertTree := (.conflictDup 3 5 8 11)
theorem t34126_ok : checkTreeNode 12 85 9 [1,0,0,5,8,3,0,0,7,4,2] [] [] t34126 = true := by
  decide +kernel
def t34125 : CertTree := (.conflictDup 2 4 8 11)
theorem t34125_ok : checkTreeNode 12 85 9 [1,0,8,5,0,3,0,0,7,4,2] [] [] t34125 = true := by
  decide +kernel
def t34124 : CertTree := (.advance 0 2 t63929)
theorem t34124_ok : checkTreeNode 12 85 9 [1,8,0,5,0,3,0,0,7,4,2] [] [] t34124 = true := by
  dsimp only [t34124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63929_ok]
  decide +kernel
def t34123 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t34123_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,0,0,7,4,2] [8] [] t34123 = true := by
  decide +kernel
def t34122 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t34122_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,0,7,8,4,2] [] [] t34122 = true := by
  decide +kernel
def t34121 : CertTree := (.branch false t63924 [(1,t63925),(2,t63926),(4,t63927),(8,t63928)])
theorem t34121_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,8,7,0,4,2] [] [] t34121 = true := by
  dsimp only [t34121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63924_ok,t63925_ok,t63926_ok,t63927_ok,t63928_ok]
  decide +kernel
def t34120 : CertTree := (.branch false t63919 [(1,t63920),(2,t63921),(6,t63922),(8,t63923)])
theorem t34120_ok : checkTreeNode 12 85 9 [1,0,0,5,8,3,0,7,0,4,2] [] [] t34120 = true := by
  dsimp only [t34120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63919_ok,t63920_ok,t63921_ok,t63922_ok,t63923_ok]
  decide +kernel
def t34119 : CertTree := (.branch false t63914 [(1,t63915),(4,t63916),(6,t63917),(8,t63918)])
theorem t34119_ok : checkTreeNode 12 85 9 [1,0,8,5,0,3,0,7,0,4,2] [] [] t34119 = true := by
  dsimp only [t34119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63914_ok,t63915_ok,t63916_ok,t63917_ok,t63918_ok]
  decide +kernel
def t34118 : CertTree := (.advance 0 2 t63913)
theorem t34118_ok : checkTreeNode 12 85 9 [1,8,0,5,0,3,0,7,0,4,2] [] [] t34118 = true := by
  dsimp only [t34118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63913_ok]
  decide +kernel
def t34117 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t34117_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,0,7,0,4,2] [8] [] t34117 = true := by
  decide +kernel
def t17230 : CertTree := (.branch false t34135 [(1,t34136),(3,t34137),(4,t34138),(6,t34139),(8,t34140)])
theorem t17230_ok : checkTreeNode 12 85 8 [1,0,7,0,0,3,0,5,0,4,2] [] [] t17230 = true := by
  dsimp only [t17230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34135_ok,t34136_ok,t34137_ok,t34138_ok,t34139_ok,t34140_ok]
  decide +kernel
def t17229 : CertTree := (.advance 0 2 t34134)
theorem t17229_ok : checkTreeNode 12 85 8 [1,7,0,0,0,3,0,5,0,4,2] [] [] t17229 = true := by
  dsimp only [t17229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34134_ok]
  decide +kernel
def t17228 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t17228_ok : checkTreeNode 12 85 8 [1,0,0,0,0,3,0,5,0,4,2] [7] [] t17228 = true := by
  decide +kernel
def t17213 : CertTree := (.branch false t34123 [(1,t34124),(2,t34125),(4,t34126),(6,t34127),(7,t34128)])
theorem t17213_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,0,7,4,2] [] [] t17213 = true := by
  dsimp only [t17213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34123_ok,t34124_ok,t34125_ok,t34126_ok,t34127_ok,t34128_ok]
  decide +kernel
def t17212 : CertTree := (.branch false t34117 [(1,t34118),(2,t34119),(4,t34120),(6,t34121),(8,t34122)])
theorem t17212_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,7,0,4,2] [] [] t17212 = true := by
  dsimp only [t17212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34117_ok,t34118_ok,t34119_ok,t34120_ok,t34121_ok,t34122_ok]
  decide +kernel
end Pure12L85
