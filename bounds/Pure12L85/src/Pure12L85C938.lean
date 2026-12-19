import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208866 : CertTree := (.conflictDup 2 4 8 11)
theorem t208866_ok : checkTreeNode 12 85 16 [1,6,11,9,10,4,8,13,15,2,3] [] [] t208866 = true := by
  decide +kernel
def t208865 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208865_ok : checkTreeNode 12 85 16 [1,6,11,9,10,4,8,13,0,2,3] [15] [] t208865 = true := by
  decide +kernel
def t208864 : CertTree := (.conflictDup 2 4 7 9)
theorem t208864_ok : checkTreeNode 12 85 16 [1,6,15,10,8,4,9,11,14,2,3] [] [] t208864 = true := by
  decide +kernel
def t208863 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208863_ok : checkTreeNode 12 85 16 [1,6,0,10,8,4,9,11,14,2,3] [15] [] t208863 = true := by
  decide +kernel
def t203758 : CertTree := (.conflictDup 3 6 7 9)
theorem t203758_ok : checkTreeNode 12 85 15 [1,6,0,11,9,4,8,10,14,2,3] [] [] t203758 = true := by
  decide +kernel
def t203757 : CertTree := (.conflictDup 1 4 4 8)
theorem t203757_ok : checkTreeNode 12 85 15 [1,6,14,11,9,4,8,10,0,2,3] [] [] t203757 = true := by
  decide +kernel
def t203756 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203756_ok : checkTreeNode 12 85 15 [1,6,0,11,9,4,8,10,0,2,3] [14] [] t203756 = true := by
  decide +kernel
def t203755 : CertTree := (.conflictDup 6 8 8 11)
theorem t203755_ok : checkTreeNode 12 85 15 [1,6,10,0,9,4,8,11,14,2,3] [] [] t203755 = true := by
  decide +kernel
def t203754 : CertTree := (.conflictDup 3 5 5 8)
theorem t203754_ok : checkTreeNode 12 85 15 [1,6,10,14,9,4,8,11,0,2,3] [] [] t203754 = true := by
  decide +kernel
def t203753 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203753_ok : checkTreeNode 12 85 15 [1,6,10,0,9,4,8,11,0,2,3] [14] [] t203753 = true := by
  decide +kernel
def t203752 : CertTree := (.conflictDup 4 7 7 11)
theorem t203752_ok : checkTreeNode 12 85 15 [1,6,0,9,14,4,8,10,11,2,3] [] [] t203752 = true := by
  decide +kernel
def t203751 : CertTree := (.conflictDup 2 4 7 10)
theorem t203751_ok : checkTreeNode 12 85 15 [1,6,14,9,0,4,8,10,11,2,3] [] [] t203751 = true := by
  decide +kernel
def t203750 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203750_ok : checkTreeNode 12 85 15 [1,6,0,9,0,4,8,10,11,2,3] [14] [] t203750 = true := by
  decide +kernel
def t203749 : CertTree := (.branch false t208865 [(8,t208866)])
theorem t203749_ok : checkTreeNode 12 85 15 [1,6,11,9,10,4,8,13,0,2,3] [] [] t203749 = true := by
  dsimp only [t203749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208865_ok,t208866_ok]
  decide +kernel
def t203748 : CertTree := (.conflictDup 0 3 8 10)
theorem t203748_ok : checkTreeNode 12 85 15 [1,6,9,11,13,4,8,10,14,2,3] [] [] t203748 = true := by
  decide +kernel
def t203747 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203747_ok : checkTreeNode 12 85 15 [1,6,9,11,13,4,8,10,0,2,3] [14] [] t203747 = true := by
  decide +kernel
def t203746 : CertTree := (.conflictDup 6 8 8 11)
theorem t203746_ok : checkTreeNode 12 85 15 [1,6,11,0,8,4,9,10,14,2,3] [] [] t203746 = true := by
  decide +kernel
def t203745 : CertTree := (.conflictDup 1 4 4 8)
theorem t203745_ok : checkTreeNode 12 85 15 [1,6,11,14,8,4,9,10,0,2,3] [] [] t203745 = true := by
  decide +kernel
def t203744 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203744_ok : checkTreeNode 12 85 15 [1,6,11,0,8,4,9,10,0,2,3] [14] [] t203744 = true := by
  decide +kernel
def t203743 : CertTree := (.branch false t208863 [(2,t208864)])
theorem t203743_ok : checkTreeNode 12 85 15 [1,6,0,10,8,4,9,11,14,2,3] [] [] t203743 = true := by
  dsimp only [t203743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208863_ok,t208864_ok]
  decide +kernel
def t203742 : CertTree := (.conflictDup 1 3 6 8)
theorem t203742_ok : checkTreeNode 12 85 15 [1,6,14,10,8,4,9,11,0,2,3] [] [] t203742 = true := by
  decide +kernel
def t203741 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203741_ok : checkTreeNode 12 85 15 [1,6,0,10,8,4,9,11,0,2,3] [14] [] t203741 = true := by
  decide +kernel
def t203740 : CertTree := (.conflictDup 1 3 8 10)
theorem t203740_ok : checkTreeNode 12 85 15 [1,6,10,0,8,4,9,11,14,2,3] [] [] t203740 = true := by
  decide +kernel
def t203739 : CertTree := (.conflictDup 2 4 5 8)
theorem t203739_ok : checkTreeNode 12 85 15 [1,6,10,14,8,4,9,11,0,2,3] [] [] t203739 = true := by
  decide +kernel
def t203738 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203738_ok : checkTreeNode 12 85 15 [1,6,10,0,8,4,9,11,0,2,3] [14] [] t203738 = true := by
  decide +kernel
def t203737 : CertTree := (.conflictDup 3 6 7 11)
theorem t203737_ok : checkTreeNode 12 85 15 [1,6,0,8,14,4,9,11,10,2,3] [] [] t203737 = true := by
  decide +kernel
def t203736 : CertTree := (.conflictDup 0 3 7 9)
theorem t203736_ok : checkTreeNode 12 85 15 [1,6,14,8,0,4,9,11,10,2,3] [] [] t203736 = true := by
  decide +kernel
def t203735 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203735_ok : checkTreeNode 12 85 15 [1,6,0,8,0,4,9,11,10,2,3] [14] [] t203735 = true := by
  decide +kernel
def t203734 : CertTree := (.conflictDup 0 4 7 10)
theorem t203734_ok : checkTreeNode 12 85 15 [1,6,11,8,0,4,9,14,10,2,3] [] [] t203734 = true := by
  decide +kernel
def t203733 : CertTree := (.conflictDup 0 3 4 6)
theorem t203733_ok : checkTreeNode 12 85 15 [1,6,11,8,14,4,9,0,10,2,3] [] [] t203733 = true := by
  decide +kernel
def t203732 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203732_ok : checkTreeNode 12 85 15 [1,6,11,8,0,4,9,0,10,2,3] [14] [] t203732 = true := by
  decide +kernel
def t191487 : CertTree := (.branch false t203756 [(2,t203757),(8,t203758)])
theorem t191487_ok : checkTreeNode 12 85 14 [1,6,0,11,9,4,8,10,0,2,3] [] [] t191487 = true := by
  dsimp only [t191487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203756_ok,t203757_ok,t203758_ok]
  decide +kernel
def t191486 : CertTree := (.branch false t203753 [(3,t203754),(8,t203755)])
theorem t191486_ok : checkTreeNode 12 85 14 [1,6,10,0,9,4,8,11,0,2,3] [] [] t191486 = true := by
  dsimp only [t191486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203753_ok,t203754_ok,t203755_ok]
  decide +kernel
def t191485 : CertTree := (.branch false t203750 [(2,t203751),(4,t203752)])
theorem t191485_ok : checkTreeNode 12 85 14 [1,6,0,9,0,4,8,10,11,2,3] [] [] t191485 = true := by
  dsimp only [t191485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203750_ok,t203751_ok,t203752_ok]
  decide +kernel
def t191484 : CertTree := (.conflictDup 6 8 8 11)
theorem t191484_ok : checkTreeNode 12 85 14 [1,6,0,9,11,4,8,10,13,2,3] [] [] t191484 = true := by
  decide +kernel
def t191483 : CertTree := (.conflictDup 2 4 5 8)
theorem t191483_ok : checkTreeNode 12 85 14 [1,6,13,9,11,4,8,10,0,2,3] [] [] t191483 = true := by
  decide +kernel
def t191482 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191482_ok : checkTreeNode 12 85 14 [1,6,0,9,11,4,8,10,0,2,3] [13] [] t191482 = true := by
  decide +kernel
def t191481 : CertTree := (.conflictDup 0 3 8 11)
theorem t191481_ok : checkTreeNode 12 85 14 [1,6,11,9,10,4,8,0,13,2,3] [] [] t191481 = true := by
  decide +kernel
def t191480 : CertTree := (.advance 4 6 t203749)
theorem t191480_ok : checkTreeNode 12 85 14 [1,6,11,9,10,4,8,13,0,2,3] [] [] t191480 = true := by
  dsimp only [t191480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203749_ok]
  decide +kernel
def t191479 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191479_ok : checkTreeNode 12 85 14 [1,6,11,9,10,4,8,0,0,2,3] [13] [] t191479 = true := by
  decide +kernel
def t191478 : CertTree := (.conflictDup 4 6 8 10)
theorem t191478_ok : checkTreeNode 12 85 14 [1,6,10,9,11,4,8,0,13,2,3] [] [] t191478 = true := by
  decide +kernel
def t191477 : CertTree := (.conflictDup 1 4 5 8)
theorem t191477_ok : checkTreeNode 12 85 14 [1,6,10,9,11,4,8,13,0,2,3] [] [] t191477 = true := by
  decide +kernel
def t191476 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191476_ok : checkTreeNode 12 85 14 [1,6,10,9,11,4,8,0,0,2,3] [13] [] t191476 = true := by
  decide +kernel
def t191475 : CertTree := (.conflictDup 6 8 8 11)
theorem t191475_ok : checkTreeNode 12 85 14 [1,6,9,11,0,4,8,10,13,2,3] [] [] t191475 = true := by
  decide +kernel
def t191474 : CertTree := (.branch false t203747 [(8,t203748)])
theorem t191474_ok : checkTreeNode 12 85 14 [1,6,9,11,13,4,8,10,0,2,3] [] [] t191474 = true := by
  dsimp only [t191474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203747_ok,t203748_ok]
  decide +kernel
def t191473 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191473_ok : checkTreeNode 12 85 14 [1,6,9,11,0,4,8,10,0,2,3] [13] [] t191473 = true := by
  decide +kernel
def t191472 : CertTree := (.conflictDup 1 3 8 10)
theorem t191472_ok : checkTreeNode 12 85 14 [1,6,9,0,10,4,8,11,13,2,3] [] [] t191472 = true := by
  decide +kernel
def t191471 : CertTree := (.conflictDup 3 5 5 8)
theorem t191471_ok : checkTreeNode 12 85 14 [1,6,9,13,10,4,8,11,0,2,3] [] [] t191471 = true := by
  decide +kernel
def t191470 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191470_ok : checkTreeNode 12 85 14 [1,6,9,0,10,4,8,11,0,2,3] [13] [] t191470 = true := by
  decide +kernel
def t191469 : CertTree := (.conflictDup 1 3 8 10)
theorem t191469_ok : checkTreeNode 12 85 14 [1,6,9,11,10,4,8,0,13,2,3] [] [] t191469 = true := by
  decide +kernel
def t191468 : CertTree := (.conflictDup 3 5 6 8)
theorem t191468_ok : checkTreeNode 12 85 14 [1,6,9,11,10,4,8,13,0,2,3] [] [] t191468 = true := by
  decide +kernel
def t191467 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191467_ok : checkTreeNode 12 85 14 [1,6,9,11,10,4,8,0,0,2,3] [13] [] t191467 = true := by
  decide +kernel
def t191466 : CertTree := (.conflictDup 0 3 8 11)
theorem t191466_ok : checkTreeNode 12 85 14 [1,6,11,0,8,4,10,9,13,2,3] [] [] t191466 = true := by
  decide +kernel
def t191465 : CertTree := (.conflictDup 0 4 4 8)
theorem t191465_ok : checkTreeNode 12 85 14 [1,6,11,13,8,4,10,9,0,2,3] [] [] t191465 = true := by
  decide +kernel
def t191464 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191464_ok : checkTreeNode 12 85 14 [1,6,11,0,8,4,10,9,0,2,3] [13] [] t191464 = true := by
  decide +kernel
def t191463 : CertTree := (.conflictDup 3 5 8 11)
theorem t191463_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,11,9,13,2,3] [] [] t191463 = true := by
  decide +kernel
def t191462 : CertTree := (.conflictDup 0 3 6 8)
theorem t191462_ok : checkTreeNode 12 85 14 [1,6,13,10,8,4,11,9,0,2,3] [] [] t191462 = true := by
  decide +kernel
def t191461 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191461_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,11,9,0,2,3] [13] [] t191461 = true := by
  decide +kernel
def t191460 : CertTree := (.conflictDup 5 7 8 10)
theorem t191460_ok : checkTreeNode 12 85 14 [1,6,10,0,8,4,11,9,13,2,3] [] [] t191460 = true := by
  decide +kernel
def t191459 : CertTree := (.conflictDup 2 4 4 7)
theorem t191459_ok : checkTreeNode 12 85 14 [1,6,10,13,8,4,11,9,0,2,3] [] [] t191459 = true := by
  decide +kernel
def t191458 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191458_ok : checkTreeNode 12 85 14 [1,6,10,0,8,4,11,9,0,2,3] [13] [] t191458 = true := by
  decide +kernel
def t191457 : CertTree := (.conflictDup 1 4 7 11)
theorem t191457_ok : checkTreeNode 12 85 14 [1,6,10,11,8,4,0,9,13,2,3] [] [] t191457 = true := by
  decide +kernel
def t191456 : CertTree := (.conflictDup 0 3 5 7)
theorem t191456_ok : checkTreeNode 12 85 14 [1,6,10,11,8,4,13,9,0,2,3] [] [] t191456 = true := by
  decide +kernel
def t191455 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191455_ok : checkTreeNode 12 85 14 [1,6,10,11,8,4,0,9,0,2,3] [13] [] t191455 = true := by
  decide +kernel
def t191454 : CertTree := (.branch false t203744 [(3,t203745),(8,t203746)])
theorem t191454_ok : checkTreeNode 12 85 14 [1,6,11,0,8,4,9,10,0,2,3] [] [] t191454 = true := by
  dsimp only [t191454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203744_ok,t203745_ok,t203746_ok]
  decide +kernel
def t191453 : CertTree := (.branch false t203741 [(2,t203742),(8,t203743)])
theorem t191453_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,9,11,0,2,3] [] [] t191453 = true := by
  dsimp only [t191453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203741_ok,t203742_ok,t203743_ok]
  decide +kernel
def t191452 : CertTree := (.branch false t203738 [(3,t203739),(8,t203740)])
theorem t191452_ok : checkTreeNode 12 85 14 [1,6,10,0,8,4,9,11,0,2,3] [] [] t191452 = true := by
  dsimp only [t191452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203738_ok,t203739_ok,t203740_ok]
  decide +kernel
def t191451 : CertTree := (.conflictDup 1 3 8 10)
theorem t191451_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,0,10,13,2,3] [] [] t191451 = true := by
  decide +kernel
def t191450 : CertTree := (.conflictDup 3 6 6 8)
theorem t191450_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,13,10,0,2,3] [] [] t191450 = true := by
  decide +kernel
def t191449 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191449_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,0,10,0,2,3] [13] [] t191449 = true := by
  decide +kernel
def t191448 : CertTree := (.conflictDup 1 3 8 10)
theorem t191448_ok : checkTreeNode 12 85 14 [1,6,9,0,8,4,10,11,13,2,3] [] [] t191448 = true := by
  decide +kernel
def t191447 : CertTree := (.conflictDup 3 5 6 8)
theorem t191447_ok : checkTreeNode 12 85 14 [1,6,9,13,8,4,10,11,0,2,3] [] [] t191447 = true := by
  decide +kernel
def t191446 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191446_ok : checkTreeNode 12 85 14 [1,6,9,0,8,4,10,11,0,2,3] [13] [] t191446 = true := by
  decide +kernel
def t191445 : CertTree := (.conflictDup 1 3 8 10)
theorem t191445_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,10,0,13,2,3] [] [] t191445 = true := by
  decide +kernel
def t191444 : CertTree := (.conflictDup 3 6 6 8)
theorem t191444_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,10,13,0,2,3] [] [] t191444 = true := by
  decide +kernel
def t191443 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191443_ok : checkTreeNode 12 85 14 [1,6,9,11,8,4,10,0,0,2,3] [13] [] t191443 = true := by
  decide +kernel
def t191442 : CertTree := (.conflictDup 3 5 8 11)
theorem t191442_ok : checkTreeNode 12 85 14 [1,6,9,10,8,4,0,11,13,2,3] [] [] t191442 = true := by
  decide +kernel
def t191441 : CertTree := (.conflictDup 1 4 4 7)
theorem t191441_ok : checkTreeNode 12 85 14 [1,6,9,10,8,4,13,11,0,2,3] [] [] t191441 = true := by
  decide +kernel
def t191440 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191440_ok : checkTreeNode 12 85 14 [1,6,9,10,8,4,0,11,0,2,3] [13] [] t191440 = true := by
  decide +kernel
def t191439 : CertTree := (.conflictDup 3 5 7 10)
theorem t191439_ok : checkTreeNode 12 85 14 [1,6,0,8,13,4,12,10,9,2,3] [] [] t191439 = true := by
  decide +kernel
def t191438 : CertTree := (.conflictDup 2 4 7 10)
theorem t191438_ok : checkTreeNode 12 85 14 [1,6,13,8,0,4,12,10,9,2,3] [] [] t191438 = true := by
  decide +kernel
def t191437 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191437_ok : checkTreeNode 12 85 14 [1,6,0,8,0,4,12,10,9,2,3] [13] [] t191437 = true := by
  decide +kernel
def t191436 : CertTree := (.branch false t203735 [(2,t203736),(4,t203737)])
theorem t191436_ok : checkTreeNode 12 85 14 [1,6,0,8,0,4,9,11,10,2,3] [] [] t191436 = true := by
  dsimp only [t191436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203735_ok,t203736_ok,t203737_ok]
  decide +kernel
def t191435 : CertTree := (.branch false t203732 [(4,t203733),(7,t203734)])
theorem t191435_ok : checkTreeNode 12 85 14 [1,6,11,8,0,4,9,0,10,2,3] [] [] t191435 = true := by
  dsimp only [t191435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203732_ok,t203733_ok,t203734_ok]
  decide +kernel
def t167013 : CertTree := (.advance 4 6 t191487)
theorem t167013_ok : checkTreeNode 12 85 13 [1,6,0,11,9,4,8,10,0,2,3] [] [] t167013 = true := by
  dsimp only [t167013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191487_ok]
  decide +kernel
def t167012 : CertTree := (.advance 4 6 t191486)
theorem t167012_ok : checkTreeNode 12 85 13 [1,6,10,0,9,4,8,11,0,2,3] [] [] t167012 = true := by
  dsimp only [t167012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191486_ok]
  decide +kernel
def t167011 : CertTree := (.advance 8 10 t191485)
theorem t167011_ok : checkTreeNode 12 85 13 [1,6,0,9,0,4,8,10,11,2,3] [] [] t167011 = true := by
  dsimp only [t167011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191485_ok]
  decide +kernel
def t167010 : CertTree := (.branch false t191482 [(2,t191483),(8,t191484)])
theorem t167010_ok : checkTreeNode 12 85 13 [1,6,0,9,11,4,8,10,0,2,3] [] [] t167010 = true := by
  dsimp only [t167010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191482_ok,t191483_ok,t191484_ok]
  decide +kernel
def t167009 : CertTree := (.branch false t191479 [(7,t191480),(8,t191481)])
theorem t167009_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,8,0,0,2,3] [] [] t167009 = true := by
  dsimp only [t167009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191479_ok,t191480_ok,t191481_ok]
  decide +kernel
def t167008 : CertTree := (.branch false t191476 [(7,t191477),(8,t191478)])
theorem t167008_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,8,0,0,2,3] [] [] t167008 = true := by
  dsimp only [t167008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191476_ok,t191477_ok,t191478_ok]
  decide +kernel
def t167007 : CertTree := (.branch false t191473 [(4,t191474),(8,t191475)])
theorem t167007_ok : checkTreeNode 12 85 13 [1,6,9,11,0,4,8,10,0,2,3] [] [] t167007 = true := by
  dsimp only [t167007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191473_ok,t191474_ok,t191475_ok]
  decide +kernel
def t167006 : CertTree := (.branch false t191470 [(3,t191471),(8,t191472)])
theorem t167006_ok : checkTreeNode 12 85 13 [1,6,9,0,10,4,8,11,0,2,3] [] [] t167006 = true := by
  dsimp only [t167006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191470_ok,t191471_ok,t191472_ok]
  decide +kernel
def t167005 : CertTree := (.branch false t191467 [(7,t191468),(8,t191469)])
theorem t167005_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,8,0,0,2,3] [] [] t167005 = true := by
  dsimp only [t167005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191467_ok,t191468_ok,t191469_ok]
  decide +kernel
def t167004 : CertTree := (.branch false t191464 [(3,t191465),(8,t191466)])
theorem t167004_ok : checkTreeNode 12 85 13 [1,6,11,0,8,4,10,9,0,2,3] [] [] t167004 = true := by
  dsimp only [t167004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191464_ok,t191465_ok,t191466_ok]
  decide +kernel
def t167003 : CertTree := (.branch false t191461 [(2,t191462),(8,t191463)])
theorem t167003_ok : checkTreeNode 12 85 13 [1,6,0,10,8,4,11,9,0,2,3] [] [] t167003 = true := by
  dsimp only [t167003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191461_ok,t191462_ok,t191463_ok]
  decide +kernel
def t167002 : CertTree := (.branch false t191458 [(3,t191459),(8,t191460)])
theorem t167002_ok : checkTreeNode 12 85 13 [1,6,10,0,8,4,11,9,0,2,3] [] [] t167002 = true := by
  dsimp only [t167002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191458_ok,t191459_ok,t191460_ok]
  decide +kernel
def t167001 : CertTree := (.branch false t191455 [(6,t191456),(8,t191457)])
theorem t167001_ok : checkTreeNode 12 85 13 [1,6,10,11,8,4,0,9,0,2,3] [] [] t167001 = true := by
  dsimp only [t167001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191455_ok,t191456_ok,t191457_ok]
  decide +kernel
def t167000 : CertTree := (.advance 5 7 t191454)
theorem t167000_ok : checkTreeNode 12 85 13 [1,6,11,0,8,4,9,10,0,2,3] [] [] t167000 = true := by
  dsimp only [t167000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191454_ok]
  decide +kernel
def t166999 : CertTree := (.advance 5 7 t191453)
theorem t166999_ok : checkTreeNode 12 85 13 [1,6,0,10,8,4,9,11,0,2,3] [] [] t166999 = true := by
  dsimp only [t166999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191453_ok]
  decide +kernel
def t166998 : CertTree := (.advance 5 7 t191452)
theorem t166998_ok : checkTreeNode 12 85 13 [1,6,10,0,8,4,9,11,0,2,3] [] [] t166998 = true := by
  dsimp only [t166998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191452_ok]
  decide +kernel
def t166997 : CertTree := (.branch false t191449 [(6,t191450),(8,t191451)])
theorem t166997_ok : checkTreeNode 12 85 13 [1,6,9,11,8,4,0,10,0,2,3] [] [] t166997 = true := by
  dsimp only [t166997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191449_ok,t191450_ok,t191451_ok]
  decide +kernel
def t166996 : CertTree := (.branch false t191446 [(3,t191447),(8,t191448)])
theorem t166996_ok : checkTreeNode 12 85 13 [1,6,9,0,8,4,10,11,0,2,3] [] [] t166996 = true := by
  dsimp only [t166996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191446_ok,t191447_ok,t191448_ok]
  decide +kernel
def t166995 : CertTree := (.branch false t191443 [(7,t191444),(8,t191445)])
theorem t166995_ok : checkTreeNode 12 85 13 [1,6,9,11,8,4,10,0,0,2,3] [] [] t166995 = true := by
  dsimp only [t166995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191443_ok,t191444_ok,t191445_ok]
  decide +kernel
def t166994 : CertTree := (.branch false t191440 [(6,t191441),(8,t191442)])
theorem t166994_ok : checkTreeNode 12 85 13 [1,6,9,10,8,4,0,11,0,2,3] [] [] t166994 = true := by
  dsimp only [t166994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191440_ok,t191441_ok,t191442_ok]
  decide +kernel
def t166993 : CertTree := (.branch false t191437 [(2,t191438),(4,t191439)])
theorem t166993_ok : checkTreeNode 12 85 13 [1,6,0,8,0,4,12,10,9,2,3] [] [] t166993 = true := by
  dsimp only [t166993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191437_ok,t191438_ok,t191439_ok]
  decide +kernel
def t166992 : CertTree := (.conflictDup 3 6 7 11)
theorem t166992_ok : checkTreeNode 12 85 13 [1,6,0,8,12,4,0,10,9,2,3] [] [] t166992 = true := by
  decide +kernel
def t166991 : CertTree := (.conflictDup 0 3 7 9)
theorem t166991_ok : checkTreeNode 12 85 13 [1,6,12,8,0,4,0,10,9,2,3] [] [] t166991 = true := by
  decide +kernel
def t166990 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166990_ok : checkTreeNode 12 85 13 [1,6,0,8,0,4,0,10,9,2,3] [12] [] t166990 = true := by
  decide +kernel
def t166989 : CertTree := (.conflictDup 4 6 8 11)
theorem t166989_ok : checkTreeNode 12 85 13 [1,6,0,8,12,4,10,9,11,2,3] [] [] t166989 = true := by
  decide +kernel
def t166988 : CertTree := (.conflictDup 2 4 7 9)
theorem t166988_ok : checkTreeNode 12 85 13 [1,6,12,8,0,4,10,9,11,2,3] [] [] t166988 = true := by
  decide +kernel
def t166987 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166987_ok : checkTreeNode 12 85 13 [1,6,0,8,0,4,10,9,11,2,3] [12] [] t166987 = true := by
  decide +kernel
def t166986 : CertTree := (.conflictDup 4 6 8 10)
theorem t166986_ok : checkTreeNode 12 85 13 [1,6,0,8,10,4,11,9,12,2,3] [] [] t166986 = true := by
  decide +kernel
def t166985 : CertTree := (.conflictDup 2 4 6 8)
theorem t166985_ok : checkTreeNode 12 85 13 [1,6,12,8,10,4,11,9,0,2,3] [] [] t166985 = true := by
  decide +kernel
def t166984 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166984_ok : checkTreeNode 12 85 13 [1,6,0,8,10,4,11,9,0,2,3] [12] [] t166984 = true := by
  decide +kernel
def t166983 : CertTree := (.conflictDup 0 3 8 11)
theorem t166983_ok : checkTreeNode 12 85 13 [1,6,10,8,11,4,0,9,12,2,3] [] [] t166983 = true := by
  decide +kernel
def t166982 : CertTree := (.conflictDup 0 4 5 8)
theorem t166982_ok : checkTreeNode 12 85 13 [1,6,10,8,11,4,12,9,0,2,3] [] [] t166982 = true := by
  decide +kernel
def t166981 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166981_ok : checkTreeNode 12 85 13 [1,6,10,8,11,4,0,9,0,2,3] [12] [] t166981 = true := by
  decide +kernel
def t166980 : CertTree := (.advance 5 7 t191436)
theorem t166980_ok : checkTreeNode 12 85 13 [1,6,0,8,0,4,9,11,10,2,3] [] [] t166980 = true := by
  dsimp only [t166980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191436_ok]
  decide +kernel
def t166979 : CertTree := (.advance 5 7 t191435)
theorem t166979_ok : checkTreeNode 12 85 13 [1,6,11,8,0,4,9,0,10,2,3] [] [] t166979 = true := by
  dsimp only [t166979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191435_ok]
  decide +kernel
def t166978 : CertTree := (.conflictDup 4 6 8 10)
theorem t166978_ok : checkTreeNode 12 85 13 [1,6,0,8,10,4,9,11,12,2,3] [] [] t166978 = true := by
  decide +kernel
def t166977 : CertTree := (.conflictDup 2 4 6 8)
theorem t166977_ok : checkTreeNode 12 85 13 [1,6,12,8,10,4,9,11,0,2,3] [] [] t166977 = true := by
  decide +kernel
def t166976 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166976_ok : checkTreeNode 12 85 13 [1,6,0,8,10,4,9,11,0,2,3] [12] [] t166976 = true := by
  decide +kernel
def t166975 : CertTree := (.conflictDup 2 4 8 11)
theorem t166975_ok : checkTreeNode 12 85 13 [1,6,9,8,0,4,10,11,12,2,3] [] [] t166975 = true := by
  decide +kernel
def t166974 : CertTree := (.conflictDup 0 3 4 6)
theorem t166974_ok : checkTreeNode 12 85 13 [1,6,9,8,12,4,10,11,0,2,3] [] [] t166974 = true := by
  decide +kernel
def t166973 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166973_ok : checkTreeNode 12 85 13 [1,6,9,8,0,4,10,11,0,2,3] [12] [] t166973 = true := by
  decide +kernel
def t166972 : CertTree := (.conflictDup 2 4 8 11)
theorem t166972_ok : checkTreeNode 12 85 13 [1,6,9,8,10,4,0,11,12,2,3] [] [] t166972 = true := by
  decide +kernel
def t166971 : CertTree := (.conflictDup 1 4 6 8)
theorem t166971_ok : checkTreeNode 12 85 13 [1,6,9,8,10,4,12,11,0,2,3] [] [] t166971 = true := by
  decide +kernel
def t166970 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166970_ok : checkTreeNode 12 85 13 [1,6,9,8,10,4,0,11,0,2,3] [12] [] t166970 = true := by
  decide +kernel
def t131219 : CertTree := (.conflictDup 4 7 7 10)
theorem t131219_ok : checkTreeNode 12 85 12 [1,6,0,0,10,4,8,9,11,2,3] [] [] t131219 = true := by
  decide +kernel
def t131218 : CertTree := (.conflictDup 3 5 5 8)
theorem t131218_ok : checkTreeNode 12 85 12 [1,6,0,11,10,4,8,9,0,2,3] [] [] t131218 = true := by
  decide +kernel
def t131217 : CertTree := (.conflictDup 1 3 6 8)
theorem t131217_ok : checkTreeNode 12 85 12 [1,6,11,0,10,4,8,9,0,2,3] [] [] t131217 = true := by
  decide +kernel
def t131216 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131216_ok : checkTreeNode 12 85 12 [1,6,0,0,10,4,8,9,0,2,3] [11] [] t131216 = true := by
  decide +kernel
def t131215 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t131215_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,8,9,11,2,3] [] [] t131215 = true := by
  decide +kernel
def t131214 : CertTree := (.conflictDup 3 5 5 8)
theorem t131214_ok : checkTreeNode 12 85 12 [1,6,0,10,11,4,8,9,0,2,3] [] [] t131214 = true := by
  decide +kernel
def t131213 : CertTree := (.conflictDup 1 3 6 8)
theorem t131213_ok : checkTreeNode 12 85 12 [1,6,11,10,0,4,8,9,0,2,3] [] [] t131213 = true := by
  decide +kernel
def t131212 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131212_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,8,9,0,2,3] [11] [] t131212 = true := by
  decide +kernel
def t131211 : CertTree := (.conflictDup 4 6 8 10)
theorem t131211_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,8,10,11,2,3] [] [] t131211 = true := by
  decide +kernel
def t131210 : CertTree := (.advance 5 7 t167013)
theorem t131210_ok : checkTreeNode 12 85 12 [1,6,0,11,9,4,8,10,0,2,3] [] [] t131210 = true := by
  dsimp only [t131210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167013_ok]
  decide +kernel
def t131209 : CertTree := (.conflictDup 0 3 6 8)
theorem t131209_ok : checkTreeNode 12 85 12 [1,6,11,0,9,4,8,10,0,2,3] [] [] t131209 = true := by
  decide +kernel
def t131208 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131208_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,8,10,0,2,3] [11] [] t131208 = true := by
  decide +kernel
def t131207 : CertTree := (.conflictDup 4 6 8 10)
theorem t131207_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,8,0,11,2,3] [] [] t131207 = true := by
  decide +kernel
def t131206 : CertTree := (.conflictDup 3 5 6 8)
theorem t131206_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,8,11,0,2,3] [] [] t131206 = true := by
  decide +kernel
def t131205 : CertTree := (.conflictDup 2 4 4 7)
theorem t131205_ok : checkTreeNode 12 85 12 [1,6,11,10,9,4,8,0,0,2,3] [] [] t131205 = true := by
  decide +kernel
def t131204 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131204_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,8,0,0,2,3] [11] [] t131204 = true := by
  decide +kernel
def t131203 : CertTree := (.conflictDup 1 3 8 11)
theorem t131203_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,8,0,11,2,3] [] [] t131203 = true := by
  decide +kernel
def t131202 : CertTree := (.advance 5 7 t167012)
theorem t131202_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,8,11,0,2,3] [] [] t131202 = true := by
  dsimp only [t131202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167012_ok]
  decide +kernel
def t131201 : CertTree := (.conflictDup 2 4 4 7)
theorem t131201_ok : checkTreeNode 12 85 12 [1,6,10,11,9,4,8,0,0,2,3] [] [] t131201 = true := by
  decide +kernel
def t131200 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t131200_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,8,0,0,2,3] [11] [] t131200 = true := by
  decide +kernel
def t131199 : CertTree := (.advance 5 7 t167011)
theorem t131199_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,8,10,11,2,3] [] [] t131199 = true := by
  dsimp only [t131199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167011_ok]
  decide +kernel
def t131198 : CertTree := (.advance 5 7 t167010)
theorem t131198_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,8,10,0,2,3] [] [] t131198 = true := by
  dsimp only [t131198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167010_ok]
  decide +kernel
def t131197 : CertTree := (.conflictDup 0 3 6 8)
theorem t131197_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,8,10,0,2,3] [] [] t131197 = true := by
  decide +kernel
def t131196 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131196_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,8,10,0,2,3] [11] [] t131196 = true := by
  decide +kernel
def t131195 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t131195_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,8,0,11,2,3] [] [] t131195 = true := by
  decide +kernel
def t131194 : CertTree := (.conflictDup 3 5 6 8)
theorem t131194_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,8,11,0,2,3] [] [] t131194 = true := by
  decide +kernel
def t131193 : CertTree := (.advance 5 7 t167009)
theorem t131193_ok : checkTreeNode 12 85 12 [1,6,11,9,10,4,8,0,0,2,3] [] [] t131193 = true := by
  dsimp only [t131193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167009_ok]
  decide +kernel
def t131192 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131192_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,8,0,0,2,3] [11] [] t131192 = true := by
  decide +kernel
def t131191 : CertTree := (.conflictDup 1 3 8 11)
theorem t131191_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,8,0,11,2,3] [] [] t131191 = true := by
  decide +kernel
def t131190 : CertTree := (.conflictDup 2 4 6 8)
theorem t131190_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,8,11,0,2,3] [] [] t131190 = true := by
  decide +kernel
def t131189 : CertTree := (.advance 5 7 t167008)
theorem t131189_ok : checkTreeNode 12 85 12 [1,6,10,9,11,4,8,0,0,2,3] [] [] t131189 = true := by
  dsimp only [t131189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167008_ok]
  decide +kernel
def t131188 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131188_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,8,0,0,2,3] [11] [] t131188 = true := by
  decide +kernel
def t131187 : CertTree := (.conflictDup 0 3 8 11)
theorem t131187_ok : checkTreeNode 12 85 12 [1,6,9,0,0,4,8,10,11,2,3] [] [] t131187 = true := by
  decide +kernel
def t131186 : CertTree := (.conflictDup 1 3 4 6)
theorem t131186_ok : checkTreeNode 12 85 12 [1,6,9,0,11,4,8,10,0,2,3] [] [] t131186 = true := by
  decide +kernel
def t131185 : CertTree := (.advance 5 7 t167007)
theorem t131185_ok : checkTreeNode 12 85 12 [1,6,9,11,0,4,8,10,0,2,3] [] [] t131185 = true := by
  dsimp only [t131185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167007_ok]
  decide +kernel
def t131184 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131184_ok : checkTreeNode 12 85 12 [1,6,9,0,0,4,8,10,0,2,3] [11] [] t131184 = true := by
  decide +kernel
def t131183 : CertTree := (.conflictDup 0 3 8 11)
theorem t131183_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,8,0,11,2,3] [] [] t131183 = true := by
  decide +kernel
def t131182 : CertTree := (.advance 5 7 t167006)
theorem t131182_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,8,11,0,2,3] [] [] t131182 = true := by
  dsimp only [t131182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167006_ok]
  decide +kernel
def t131181 : CertTree := (.advance 5 7 t167005)
theorem t131181_ok : checkTreeNode 12 85 12 [1,6,9,11,10,4,8,0,0,2,3] [] [] t131181 = true := by
  dsimp only [t131181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167005_ok]
  decide +kernel
def t131180 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t131180_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,8,0,0,2,3] [11] [] t131180 = true := by
  decide +kernel
def t131179 : CertTree := (.conflictDup 0 3 8 11)
theorem t131179_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,8,0,11,2,3] [] [] t131179 = true := by
  decide +kernel
def t131178 : CertTree := (.conflictDup 2 4 6 8)
theorem t131178_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,8,11,0,2,3] [] [] t131178 = true := by
  decide +kernel
def t131177 : CertTree := (.conflictDup 1 3 4 6)
theorem t131177_ok : checkTreeNode 12 85 12 [1,6,9,10,11,4,8,0,0,2,3] [] [] t131177 = true := by
  decide +kernel
def t131176 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131176_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,8,0,0,2,3] [11] [] t131176 = true := by
  decide +kernel
def t131175 : CertTree := (.conflictDup 4 7 7 10)
theorem t131175_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,10,9,11,2,3] [] [] t131175 = true := by
  decide +kernel
def t131174 : CertTree := (.conflictDup 3 5 6 8)
theorem t131174_ok : checkTreeNode 12 85 12 [1,6,0,11,8,4,10,9,0,2,3] [] [] t131174 = true := by
  decide +kernel
def t131173 : CertTree := (.advance 4 6 t167004)
theorem t131173_ok : checkTreeNode 12 85 12 [1,6,11,0,8,4,10,9,0,2,3] [] [] t131173 = true := by
  dsimp only [t131173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167004_ok]
  decide +kernel
def t131172 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131172_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,10,9,0,2,3] [11] [] t131172 = true := by
  decide +kernel
def t131171 : CertTree := (.conflictDup 3 6 7 10)
theorem t131171_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,0,9,11,2,3] [] [] t131171 = true := by
  decide +kernel
def t131170 : CertTree := (.advance 4 6 t167003)
theorem t131170_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,11,9,0,2,3] [] [] t131170 = true := by
  dsimp only [t131170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167003_ok]
  decide +kernel
def t131169 : CertTree := (.conflictDup 0 3 3 5)
theorem t131169_ok : checkTreeNode 12 85 12 [1,6,11,10,8,4,0,9,0,2,3] [] [] t131169 = true := by
  decide +kernel
def t131168 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131168_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,0,9,0,2,3] [11] [] t131168 = true := by
  decide +kernel
def t131167 : CertTree := (.conflictDup 1 3 8 11)
theorem t131167_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,0,9,11,2,3] [] [] t131167 = true := by
  decide +kernel
def t131166 : CertTree := (.advance 4 6 t167002)
theorem t131166_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,11,9,0,2,3] [] [] t131166 = true := by
  dsimp only [t131166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167002_ok]
  decide +kernel
def t131165 : CertTree := (.advance 4 6 t167001)
theorem t131165_ok : checkTreeNode 12 85 12 [1,6,10,11,8,4,0,9,0,2,3] [] [] t131165 = true := by
  dsimp only [t131165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167001_ok]
  decide +kernel
def t131164 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131164_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,0,9,0,2,3] [11] [] t131164 = true := by
  decide +kernel
def t131163 : CertTree := (.conflictDup 5 7 8 10)
theorem t131163_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,9,10,11,2,3] [] [] t131163 = true := by
  decide +kernel
def t131162 : CertTree := (.conflictDup 3 5 6 8)
theorem t131162_ok : checkTreeNode 12 85 12 [1,6,0,11,8,4,9,10,0,2,3] [] [] t131162 = true := by
  decide +kernel
def t131161 : CertTree := (.advance 4 6 t167000)
theorem t131161_ok : checkTreeNode 12 85 12 [1,6,11,0,8,4,9,10,0,2,3] [] [] t131161 = true := by
  dsimp only [t131161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167000_ok]
  decide +kernel
def t131160 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131160_ok : checkTreeNode 12 85 12 [1,6,0,0,8,4,9,10,0,2,3] [11] [] t131160 = true := by
  decide +kernel
def t131159 : CertTree := (.conflictDup 5 7 8 10)
theorem t131159_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,9,0,11,2,3] [] [] t131159 = true := by
  decide +kernel
def t131158 : CertTree := (.advance 4 6 t166999)
theorem t131158_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,9,11,0,2,3] [] [] t131158 = true := by
  dsimp only [t131158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166999_ok]
  decide +kernel
def t131157 : CertTree := (.conflictDup 2 4 4 7)
theorem t131157_ok : checkTreeNode 12 85 12 [1,6,11,10,8,4,9,0,0,2,3] [] [] t131157 = true := by
  decide +kernel
def t131156 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131156_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,9,0,0,2,3] [11] [] t131156 = true := by
  decide +kernel
def t131155 : CertTree := (.conflictDup 1 3 8 11)
theorem t131155_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,9,0,11,2,3] [] [] t131155 = true := by
  decide +kernel
def t131154 : CertTree := (.advance 4 6 t166998)
theorem t131154_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,9,11,0,2,3] [] [] t131154 = true := by
  dsimp only [t131154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166998_ok]
  decide +kernel
def t131153 : CertTree := (.conflictDup 2 4 4 7)
theorem t131153_ok : checkTreeNode 12 85 12 [1,6,10,11,8,4,9,0,0,2,3] [] [] t131153 = true := by
  decide +kernel
def t131152 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t131152_ok : checkTreeNode 12 85 12 [1,6,10,0,8,4,9,0,0,2,3] [11] [] t131152 = true := by
  decide +kernel
def t131151 : CertTree := (.conflictDup 3 6 7 9)
theorem t131151_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,0,10,11,2,3] [] [] t131151 = true := by
  decide +kernel
def t131150 : CertTree := (.conflictDup 3 6 6 8)
theorem t131150_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,11,10,0,2,3] [] [] t131150 = true := by
  decide +kernel
def t131149 : CertTree := (.conflictDup 1 3 3 5)
theorem t131149_ok : checkTreeNode 12 85 12 [1,6,11,9,8,4,0,10,0,2,3] [] [] t131149 = true := by
  decide +kernel
def t131148 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131148_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,0,10,0,2,3] [11] [] t131148 = true := by
  decide +kernel
def t131147 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t131147_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,10,0,11,2,3] [] [] t131147 = true := by
  decide +kernel
def t131146 : CertTree := (.conflictDup 3 6 6 8)
theorem t131146_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,10,11,0,2,3] [] [] t131146 = true := by
  decide +kernel
def t131145 : CertTree := (.conflictDup 1 3 3 5)
theorem t131145_ok : checkTreeNode 12 85 12 [1,6,11,9,8,4,10,0,0,2,3] [] [] t131145 = true := by
  decide +kernel
def t131144 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131144_ok : checkTreeNode 12 85 12 [1,6,0,9,8,4,10,0,0,2,3] [11] [] t131144 = true := by
  decide +kernel
def t131143 : CertTree := (.conflictDup 0 3 8 11)
theorem t131143_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,0,10,11,2,3] [] [] t131143 = true := by
  decide +kernel
def t131142 : CertTree := (.conflictDup 1 3 5 7)
theorem t131142_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,11,10,0,2,3] [] [] t131142 = true := by
  decide +kernel
def t131141 : CertTree := (.advance 4 6 t166997)
theorem t131141_ok : checkTreeNode 12 85 12 [1,6,9,11,8,4,0,10,0,2,3] [] [] t131141 = true := by
  dsimp only [t131141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166997_ok]
  decide +kernel
def t131140 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131140_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,0,10,0,2,3] [11] [] t131140 = true := by
  decide +kernel
def t131139 : CertTree := (.conflictDup 0 3 8 11)
theorem t131139_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,10,0,11,2,3] [] [] t131139 = true := by
  decide +kernel
def t131138 : CertTree := (.advance 4 6 t166996)
theorem t131138_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,10,11,0,2,3] [] [] t131138 = true := by
  dsimp only [t131138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166996_ok]
  decide +kernel
def t131137 : CertTree := (.advance 4 6 t166995)
theorem t131137_ok : checkTreeNode 12 85 12 [1,6,9,11,8,4,10,0,0,2,3] [] [] t131137 = true := by
  dsimp only [t131137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166995_ok]
  decide +kernel
def t131136 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t131136_ok : checkTreeNode 12 85 12 [1,6,9,0,8,4,10,0,0,2,3] [11] [] t131136 = true := by
  decide +kernel
def t131135 : CertTree := (.conflictDup 0 3 8 11)
theorem t131135_ok : checkTreeNode 12 85 12 [1,6,9,10,8,4,0,0,11,2,3] [] [] t131135 = true := by
  decide +kernel
def t131134 : CertTree := (.advance 4 6 t166994)
theorem t131134_ok : checkTreeNode 12 85 12 [1,6,9,10,8,4,0,11,0,2,3] [] [] t131134 = true := by
  dsimp only [t131134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166994_ok]
  decide +kernel
def t131133 : CertTree := (.conflictDup 1 3 5 7)
theorem t131133_ok : checkTreeNode 12 85 12 [1,6,9,10,8,4,11,0,0,2,3] [] [] t131133 = true := by
  decide +kernel
def t131132 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t131132_ok : checkTreeNode 12 85 12 [1,6,9,10,8,4,0,0,0,2,3] [11] [] t131132 = true := by
  decide +kernel
def t131131 : CertTree := (.branch false t166990 [(2,t166991),(4,t166992),(6,t166993)])
theorem t131131_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,0,10,9,2,3] [] [] t131131 = true := by
  dsimp only [t131131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166990_ok,t166991_ok,t166992_ok,t166993_ok]
  decide +kernel
def t131130 : CertTree := (.conflictDup 5 7 8 11)
theorem t131130_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,11,9,10,2,3] [] [] t131130 = true := by
  decide +kernel
def t131129 : CertTree := (.conflictDup 4 6 8 11)
theorem t131129_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,0,9,10,2,3] [] [] t131129 = true := by
  decide +kernel
def t131128 : CertTree := (.conflictDup 2 4 7 9)
theorem t131128_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,0,9,10,2,3] [] [] t131128 = true := by
  decide +kernel
def t131127 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t131127_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,0,9,10,2,3] [11] [] t131127 = true := by
  decide +kernel
def t131126 : CertTree := (.branch false t166987 [(2,t166988),(4,t166989)])
theorem t131126_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,10,9,11,2,3] [] [] t131126 = true := by
  dsimp only [t131126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166987_ok,t166988_ok,t166989_ok]
  decide +kernel
def t131125 : CertTree := (.conflictDup 3 5 6 8)
theorem t131125_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,10,9,0,2,3] [] [] t131125 = true := by
  decide +kernel
def t131124 : CertTree := (.conflictDup 2 4 6 8)
theorem t131124_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,10,9,0,2,3] [] [] t131124 = true := by
  decide +kernel
def t131123 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131123_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,10,9,0,2,3] [11] [] t131123 = true := by
  decide +kernel
def t131122 : CertTree := (.conflictDup 3 6 7 10)
theorem t131122_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,0,9,11,2,3] [] [] t131122 = true := by
  decide +kernel
def t131121 : CertTree := (.branch false t166984 [(2,t166985),(8,t166986)])
theorem t131121_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,11,9,0,2,3] [] [] t131121 = true := by
  dsimp only [t131121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166984_ok,t166985_ok,t166986_ok]
  decide +kernel
def t131120 : CertTree := (.conflictDup 0 3 3 5)
theorem t131120_ok : checkTreeNode 12 85 12 [1,6,11,8,10,4,0,9,0,2,3] [] [] t131120 = true := by
  decide +kernel
def t131119 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131119_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,0,9,0,2,3] [11] [] t131119 = true := by
  decide +kernel
def t131118 : CertTree := (.conflictDup 1 3 8 11)
theorem t131118_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,0,9,11,2,3] [] [] t131118 = true := by
  decide +kernel
def t131117 : CertTree := (.conflictDup 1 4 5 8)
theorem t131117_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,11,9,0,2,3] [] [] t131117 = true := by
  decide +kernel
def t131116 : CertTree := (.branch false t166981 [(6,t166982),(8,t166983)])
theorem t131116_ok : checkTreeNode 12 85 12 [1,6,10,8,11,4,0,9,0,2,3] [] [] t131116 = true := by
  dsimp only [t131116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166981_ok,t166982_ok,t166983_ok]
  decide +kernel
def t131115 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131115_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,0,9,0,2,3] [11] [] t131115 = true := by
  decide +kernel
def t131114 : CertTree := (.advance 8 10 t166980)
theorem t131114_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,9,11,10,2,3] [] [] t131114 = true := by
  dsimp only [t131114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166980_ok]
  decide +kernel
def t131113 : CertTree := (.conflictDup 4 6 8 11)
theorem t131113_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,9,0,10,2,3] [] [] t131113 = true := by
  decide +kernel
def t131112 : CertTree := (.advance 8 10 t166979)
theorem t131112_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,9,0,10,2,3] [] [] t131112 = true := by
  dsimp only [t131112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166979_ok]
  decide +kernel
def t131111 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t131111_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,9,0,10,2,3] [11] [] t131111 = true := by
  decide +kernel
def t131110 : CertTree := (.conflictDup 5 7 8 10)
theorem t131110_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,9,10,11,2,3] [] [] t131110 = true := by
  decide +kernel
def t131109 : CertTree := (.conflictDup 3 5 6 8)
theorem t131109_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,9,10,0,2,3] [] [] t131109 = true := by
  decide +kernel
def t131108 : CertTree := (.conflictDup 2 4 6 8)
theorem t131108_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,9,10,0,2,3] [] [] t131108 = true := by
  decide +kernel
def t131107 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131107_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,9,10,0,2,3] [11] [] t131107 = true := by
  decide +kernel
def t131106 : CertTree := (.conflictDup 5 7 8 10)
theorem t131106_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,9,0,11,2,3] [] [] t131106 = true := by
  decide +kernel
def t131105 : CertTree := (.branch false t166976 [(2,t166977),(8,t166978)])
theorem t131105_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,9,11,0,2,3] [] [] t131105 = true := by
  dsimp only [t131105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166976_ok,t166977_ok,t166978_ok]
  decide +kernel
def t131104 : CertTree := (.conflictDup 0 3 3 5)
theorem t131104_ok : checkTreeNode 12 85 12 [1,6,11,8,10,4,9,0,0,2,3] [] [] t131104 = true := by
  decide +kernel
def t131103 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131103_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,9,0,0,2,3] [11] [] t131103 = true := by
  decide +kernel
def t131102 : CertTree := (.conflictDup 1 3 8 11)
theorem t131102_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,9,0,11,2,3] [] [] t131102 = true := by
  decide +kernel
def t131101 : CertTree := (.conflictDup 1 4 5 8)
theorem t131101_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,9,11,0,2,3] [] [] t131101 = true := by
  decide +kernel
def t131100 : CertTree := (.conflictDup 1 4 4 7)
theorem t131100_ok : checkTreeNode 12 85 12 [1,6,10,8,11,4,9,0,0,2,3] [] [] t131100 = true := by
  decide +kernel
def t131099 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131099_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,9,0,0,2,3] [11] [] t131099 = true := by
  decide +kernel
def t131098 : CertTree := (.conflictDup 3 6 7 9)
theorem t131098_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,0,11,10,2,3] [] [] t131098 = true := by
  decide +kernel
def t131097 : CertTree := (.conflictDup 5 7 8 11)
theorem t131097_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,11,0,10,2,3] [] [] t131097 = true := by
  decide +kernel
def t131096 : CertTree := (.conflictDup 1 3 3 5)
theorem t131096_ok : checkTreeNode 12 85 12 [1,6,11,8,9,4,0,0,10,2,3] [] [] t131096 = true := by
  decide +kernel
def t131095 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t131095_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,0,0,10,2,3] [11] [] t131095 = true := by
  decide +kernel
def t131094 : CertTree := (.conflictDup 4 6 8 10)
theorem t131094_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,0,10,11,2,3] [] [] t131094 = true := by
  decide +kernel
def t131093 : CertTree := (.conflictDup 3 6 6 8)
theorem t131093_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,11,10,0,2,3] [] [] t131093 = true := by
  decide +kernel
def t131092 : CertTree := (.conflictDup 1 3 3 5)
theorem t131092_ok : checkTreeNode 12 85 12 [1,6,11,8,9,4,0,10,0,2,3] [] [] t131092 = true := by
  decide +kernel
def t131091 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131091_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,0,10,0,2,3] [11] [] t131091 = true := by
  decide +kernel
def t131090 : CertTree := (.conflictDup 4 6 8 10)
theorem t131090_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,10,0,11,2,3] [] [] t131090 = true := by
  decide +kernel
def t131089 : CertTree := (.conflictDup 3 6 6 8)
theorem t131089_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,10,11,0,2,3] [] [] t131089 = true := by
  decide +kernel
def t131088 : CertTree := (.conflictDup 1 3 3 5)
theorem t131088_ok : checkTreeNode 12 85 12 [1,6,11,8,9,4,10,0,0,2,3] [] [] t131088 = true := by
  decide +kernel
def t131087 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131087_ok : checkTreeNode 12 85 12 [1,6,0,8,9,4,10,0,0,2,3] [11] [] t131087 = true := by
  decide +kernel
def t131086 : CertTree := (.conflictDup 0 3 8 11)
theorem t131086_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,0,10,11,2,3] [] [] t131086 = true := by
  decide +kernel
def t131085 : CertTree := (.conflictDup 1 3 5 7)
theorem t131085_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,11,10,0,2,3] [] [] t131085 = true := by
  decide +kernel
def t131084 : CertTree := (.conflictDup 1 3 4 6)
theorem t131084_ok : checkTreeNode 12 85 12 [1,6,9,8,11,4,0,10,0,2,3] [] [] t131084 = true := by
  decide +kernel
def t131083 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131083_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,0,10,0,2,3] [11] [] t131083 = true := by
  decide +kernel
def t131082 : CertTree := (.conflictDup 0 3 8 11)
theorem t131082_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,10,0,11,2,3] [] [] t131082 = true := by
  decide +kernel
def t131081 : CertTree := (.branch false t166973 [(4,t166974),(8,t166975)])
theorem t131081_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,10,11,0,2,3] [] [] t131081 = true := by
  dsimp only [t131081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166973_ok,t166974_ok,t166975_ok]
  decide +kernel
def t131080 : CertTree := (.conflictDup 1 3 4 6)
theorem t131080_ok : checkTreeNode 12 85 12 [1,6,9,8,11,4,10,0,0,2,3] [] [] t131080 = true := by
  decide +kernel
def t131079 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131079_ok : checkTreeNode 12 85 12 [1,6,9,8,0,4,10,0,0,2,3] [11] [] t131079 = true := by
  decide +kernel
def t131078 : CertTree := (.conflictDup 0 3 8 11)
theorem t131078_ok : checkTreeNode 12 85 12 [1,6,9,8,10,4,0,0,11,2,3] [] [] t131078 = true := by
  decide +kernel
def t131077 : CertTree := (.branch false t166970 [(6,t166971),(8,t166972)])
theorem t131077_ok : checkTreeNode 12 85 12 [1,6,9,8,10,4,0,11,0,2,3] [] [] t131077 = true := by
  dsimp only [t131077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166970_ok,t166971_ok,t166972_ok]
  decide +kernel
def t131076 : CertTree := (.conflictDup 1 3 5 7)
theorem t131076_ok : checkTreeNode 12 85 12 [1,6,9,8,10,4,11,0,0,2,3] [] [] t131076 = true := by
  decide +kernel
def t131075 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t131075_ok : checkTreeNode 12 85 12 [1,6,9,8,10,4,0,0,0,2,3] [11] [] t131075 = true := by
  decide +kernel
def t93191 : CertTree := (.conflictDup 5 7 8 10)
theorem t93191_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,8,9,10,2,3] [] [] t93191 = true := by
  decide +kernel
def t93190 : CertTree := (.branch false t131216 [(2,t131217),(3,t131218),(8,t131219)])
theorem t93190_ok : checkTreeNode 12 85 11 [1,6,0,0,10,4,8,9,0,2,3] [] [] t93190 = true := by
  dsimp only [t93190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131216_ok,t131217_ok,t131218_ok,t131219_ok]
  decide +kernel
def t93189 : CertTree := (.branch false t131212 [(2,t131213),(4,t131214),(8,t131215)])
theorem t93189_ok : checkTreeNode 12 85 11 [1,6,0,10,0,4,8,9,0,2,3] [] [] t93189 = true := by
  dsimp only [t93189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131212_ok,t131213_ok,t131214_ok,t131215_ok]
  decide +kernel
def t93188 : CertTree := (.conflictDup 0 3 6 8)
theorem t93188_ok : checkTreeNode 12 85 11 [1,6,10,0,0,4,8,9,0,2,3] [] [] t93188 = true := by
  decide +kernel
def t93187 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t93187_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,8,9,0,2,3] [10] [] t93187 = true := by
  decide +kernel
def t93186 : CertTree := (.conflictDup 5 7 8 10)
theorem t93186_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,8,0,10,2,3] [] [] t93186 = true := by
  decide +kernel
def t93185 : CertTree := (.branch false t131208 [(2,t131209),(3,t131210),(8,t131211)])
theorem t93185_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,8,10,0,2,3] [] [] t93185 = true := by
  dsimp only [t93185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131208_ok,t131209_ok,t131210_ok,t131211_ok]
  decide +kernel
def t93184 : CertTree := (.branch false t131204 [(2,t131205),(7,t131206),(8,t131207)])
theorem t93184_ok : checkTreeNode 12 85 11 [1,6,0,10,9,4,8,0,0,2,3] [] [] t93184 = true := by
  dsimp only [t93184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131204_ok,t131205_ok,t131206_ok,t131207_ok]
  decide +kernel
def t93183 : CertTree := (.branch false t131200 [(3,t131201),(7,t131202),(8,t131203)])
theorem t93183_ok : checkTreeNode 12 85 11 [1,6,10,0,9,4,8,0,0,2,3] [] [] t93183 = true := by
  dsimp only [t93183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131200_ok,t131201_ok,t131202_ok,t131203_ok]
  decide +kernel
def t93182 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t93182_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,8,0,0,2,3] [10] [] t93182 = true := by
  decide +kernel
def t93181 : CertTree := (.conflictDup 5 7 8 10)
theorem t93181_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,8,0,10,2,3] [] [] t93181 = true := by
  decide +kernel
def t93180 : CertTree := (.branch false t131196 [(2,t131197),(4,t131198),(8,t131199)])
theorem t93180_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,8,10,0,2,3] [] [] t93180 = true := by
  dsimp only [t93180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131196_ok,t131197_ok,t131198_ok,t131199_ok]
  decide +kernel
def t93179 : CertTree := (.branch false t131192 [(2,t131193),(7,t131194),(8,t131195)])
theorem t93179_ok : checkTreeNode 12 85 11 [1,6,0,9,10,4,8,0,0,2,3] [] [] t93179 = true := by
  dsimp only [t93179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131192_ok,t131193_ok,t131194_ok,t131195_ok]
  decide +kernel
def t93178 : CertTree := (.branch false t131188 [(4,t131189),(7,t131190),(8,t131191)])
theorem t93178_ok : checkTreeNode 12 85 11 [1,6,10,9,0,4,8,0,0,2,3] [] [] t93178 = true := by
  dsimp only [t93178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131188_ok,t131189_ok,t131190_ok,t131191_ok]
  decide +kernel
def t93177 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t93177_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,8,0,0,2,3] [10] [] t93177 = true := by
  decide +kernel
def t93176 : CertTree := (.conflictDup 1 3 8 11)
theorem t93176_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,8,0,10,2,3] [] [] t93176 = true := by
  decide +kernel
def t93175 : CertTree := (.branch false t131184 [(3,t131185),(4,t131186),(8,t131187)])
theorem t93175_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,8,10,0,2,3] [] [] t93175 = true := by
  dsimp only [t93175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131184_ok,t131185_ok,t131186_ok,t131187_ok]
  decide +kernel
def t93174 : CertTree := (.branch false t131180 [(3,t131181),(7,t131182),(8,t131183)])
theorem t93174_ok : checkTreeNode 12 85 11 [1,6,9,0,10,4,8,0,0,2,3] [] [] t93174 = true := by
  dsimp only [t93174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131180_ok,t131181_ok,t131182_ok,t131183_ok]
  decide +kernel
def t93173 : CertTree := (.branch false t131176 [(4,t131177),(7,t131178),(8,t131179)])
theorem t93173_ok : checkTreeNode 12 85 11 [1,6,9,10,0,4,8,0,0,2,3] [] [] t93173 = true := by
  dsimp only [t93173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131176_ok,t131177_ok,t131178_ok,t131179_ok]
  decide +kernel
def t93172 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t93172_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,8,0,0,2,3] [10] [] t93172 = true := by
  decide +kernel
def t93171 : CertTree := (.conflictDup 4 6 8 10)
theorem t93171_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,0,9,10,2,3] [] [] t93171 = true := by
  decide +kernel
def t93170 : CertTree := (.branch false t131172 [(2,t131173),(3,t131174),(8,t131175)])
theorem t93170_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,10,9,0,2,3] [] [] t93170 = true := by
  dsimp only [t93170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131172_ok,t131173_ok,t131174_ok,t131175_ok]
  decide +kernel
def t93169 : CertTree := (.branch false t131168 [(2,t131169),(6,t131170),(8,t131171)])
theorem t93169_ok : checkTreeNode 12 85 11 [1,6,0,10,8,4,0,9,0,2,3] [] [] t93169 = true := by
  dsimp only [t93169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131168_ok,t131169_ok,t131170_ok,t131171_ok]
  decide +kernel
def t93168 : CertTree := (.branch false t131164 [(3,t131165),(6,t131166),(8,t131167)])
theorem t93168_ok : checkTreeNode 12 85 11 [1,6,10,0,8,4,0,9,0,2,3] [] [] t93168 = true := by
  dsimp only [t93168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131164_ok,t131165_ok,t131166_ok,t131167_ok]
  decide +kernel
def t93167 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93167_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,0,9,0,2,3] [10] [] t93167 = true := by
  decide +kernel
def t93166 : CertTree := (.conflictDup 4 6 8 10)
theorem t93166_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,9,0,10,2,3] [] [] t93166 = true := by
  decide +kernel
def t93165 : CertTree := (.branch false t131160 [(2,t131161),(3,t131162),(8,t131163)])
theorem t93165_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,9,10,0,2,3] [] [] t93165 = true := by
  dsimp only [t93165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131160_ok,t131161_ok,t131162_ok,t131163_ok]
  decide +kernel
def t93164 : CertTree := (.branch false t131156 [(2,t131157),(7,t131158),(8,t131159)])
theorem t93164_ok : checkTreeNode 12 85 11 [1,6,0,10,8,4,9,0,0,2,3] [] [] t93164 = true := by
  dsimp only [t93164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131156_ok,t131157_ok,t131158_ok,t131159_ok]
  decide +kernel
def t93163 : CertTree := (.branch false t131152 [(3,t131153),(7,t131154),(8,t131155)])
theorem t93163_ok : checkTreeNode 12 85 11 [1,6,10,0,8,4,9,0,0,2,3] [] [] t93163 = true := by
  dsimp only [t93163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131152_ok,t131153_ok,t131154_ok,t131155_ok]
  decide +kernel
def t93162 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t93162_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,9,0,0,2,3] [10] [] t93162 = true := by
  decide +kernel
def t93161 : CertTree := (.conflictDup 4 6 8 10)
theorem t93161_ok : checkTreeNode 12 85 11 [1,6,0,9,8,4,0,0,10,2,3] [] [] t93161 = true := by
  decide +kernel
def t93160 : CertTree := (.branch false t131148 [(2,t131149),(6,t131150),(8,t131151)])
theorem t93160_ok : checkTreeNode 12 85 11 [1,6,0,9,8,4,0,10,0,2,3] [] [] t93160 = true := by
  dsimp only [t93160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131148_ok,t131149_ok,t131150_ok,t131151_ok]
  decide +kernel
def t93159 : CertTree := (.branch false t131144 [(2,t131145),(7,t131146),(8,t131147)])
theorem t93159_ok : checkTreeNode 12 85 11 [1,6,0,9,8,4,10,0,0,2,3] [] [] t93159 = true := by
  dsimp only [t93159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131144_ok,t131145_ok,t131146_ok,t131147_ok]
  decide +kernel
def t93158 : CertTree := (.conflictDup 0 3 3 5)
theorem t93158_ok : checkTreeNode 12 85 11 [1,6,10,9,8,4,0,0,0,2,3] [] [] t93158 = true := by
  decide +kernel
def t93157 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t93157_ok : checkTreeNode 12 85 11 [1,6,0,9,8,4,0,0,0,2,3] [10] [] t93157 = true := by
  decide +kernel
def t93156 : CertTree := (.conflictDup 1 3 8 11)
theorem t93156_ok : checkTreeNode 12 85 11 [1,6,9,0,8,4,0,0,10,2,3] [] [] t93156 = true := by
  decide +kernel
def t93155 : CertTree := (.branch false t131140 [(3,t131141),(6,t131142),(8,t131143)])
theorem t93155_ok : checkTreeNode 12 85 11 [1,6,9,0,8,4,0,10,0,2,3] [] [] t93155 = true := by
  dsimp only [t93155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131140_ok,t131141_ok,t131142_ok,t131143_ok]
  decide +kernel
def t93154 : CertTree := (.branch false t131136 [(3,t131137),(7,t131138),(8,t131139)])
theorem t93154_ok : checkTreeNode 12 85 11 [1,6,9,0,8,4,10,0,0,2,3] [] [] t93154 = true := by
  dsimp only [t93154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131136_ok,t131137_ok,t131138_ok,t131139_ok]
  decide +kernel
def t93153 : CertTree := (.branch false t131132 [(6,t131133),(7,t131134),(8,t131135)])
theorem t93153_ok : checkTreeNode 12 85 11 [1,6,9,10,8,4,0,0,0,2,3] [] [] t93153 = true := by
  dsimp only [t93153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131132_ok,t131133_ok,t131134_ok,t131135_ok]
  decide +kernel
def t93152 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t93152_ok : checkTreeNode 12 85 11 [1,6,9,0,8,4,0,0,0,2,3] [10] [] t93152 = true := by
  decide +kernel
def t93151 : CertTree := (.advance 8 10 t131131)
theorem t93151_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,0,10,9,2,3] [] [] t93151 = true := by
  dsimp only [t93151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131131_ok]
  decide +kernel
def t93150 : CertTree := (.conflictDup 5 7 8 11)
theorem t93150_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,10,0,9,2,3] [] [] t93150 = true := by
  decide +kernel
def t93149 : CertTree := (.conflictDup 4 6 8 11)
theorem t93149_ok : checkTreeNode 12 85 11 [1,6,0,8,10,4,0,0,9,2,3] [] [] t93149 = true := by
  decide +kernel
def t93148 : CertTree := (.dual 10002 [(1429,p 0x5d11ce61a3148),(1428,p 0x113c7398314a),(1429,p 0x113c7398294a)] [])
theorem t93148_ok : checkTreeNode 12 85 11 [1,6,10,8,0,4,0,0,9,2,3] [] [] t93148 = true := by
  decide +kernel
def t93147 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t93147_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,0,0,9,2,3] [10] [] t93147 = true := by
  decide +kernel
def t93146 : CertTree := (.branch false t131127 [(2,t131128),(4,t131129),(6,t131130)])
theorem t93146_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,0,9,10,2,3] [] [] t93146 = true := by
  dsimp only [t93146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131127_ok,t131128_ok,t131129_ok,t131130_ok]
  decide +kernel
def t93145 : CertTree := (.branch false t131123 [(2,t131124),(4,t131125),(8,t131126)])
theorem t93145_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,10,9,0,2,3] [] [] t93145 = true := by
  dsimp only [t93145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131123_ok,t131124_ok,t131125_ok,t131126_ok]
  decide +kernel
def t93144 : CertTree := (.branch false t131119 [(2,t131120),(6,t131121),(8,t131122)])
theorem t93144_ok : checkTreeNode 12 85 11 [1,6,0,8,10,4,0,9,0,2,3] [] [] t93144 = true := by
  dsimp only [t93144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131119_ok,t131120_ok,t131121_ok,t131122_ok]
  decide +kernel
def t93143 : CertTree := (.branch false t131115 [(4,t131116),(6,t131117),(8,t131118)])
theorem t93143_ok : checkTreeNode 12 85 11 [1,6,10,8,0,4,0,9,0,2,3] [] [] t93143 = true := by
  dsimp only [t93143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131115_ok,t131116_ok,t131117_ok,t131118_ok]
  decide +kernel
def t93142 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93142_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,0,9,0,2,3] [10] [] t93142 = true := by
  decide +kernel
def t93141 : CertTree := (.branch false t131111 [(2,t131112),(4,t131113),(7,t131114)])
theorem t93141_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,9,0,10,2,3] [] [] t93141 = true := by
  dsimp only [t93141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131111_ok,t131112_ok,t131113_ok,t131114_ok]
  decide +kernel
def t93140 : CertTree := (.branch false t131107 [(2,t131108),(4,t131109),(8,t131110)])
theorem t93140_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,9,10,0,2,3] [] [] t93140 = true := by
  dsimp only [t93140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131107_ok,t131108_ok,t131109_ok,t131110_ok]
  decide +kernel
def t93139 : CertTree := (.branch false t131103 [(2,t131104),(7,t131105),(8,t131106)])
theorem t93139_ok : checkTreeNode 12 85 11 [1,6,0,8,10,4,9,0,0,2,3] [] [] t93139 = true := by
  dsimp only [t93139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131103_ok,t131104_ok,t131105_ok,t131106_ok]
  decide +kernel
def t93138 : CertTree := (.branch false t131099 [(4,t131100),(7,t131101),(8,t131102)])
theorem t93138_ok : checkTreeNode 12 85 11 [1,6,10,8,0,4,9,0,0,2,3] [] [] t93138 = true := by
  dsimp only [t93138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131099_ok,t131100_ok,t131101_ok,t131102_ok]
  decide +kernel
def t93137 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t93137_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,9,0,0,2,3] [10] [] t93137 = true := by
  decide +kernel
def t93136 : CertTree := (.branch false t131095 [(2,t131096),(6,t131097),(7,t131098)])
theorem t93136_ok : checkTreeNode 12 85 11 [1,6,0,8,9,4,0,0,10,2,3] [] [] t93136 = true := by
  dsimp only [t93136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131095_ok,t131096_ok,t131097_ok,t131098_ok]
  decide +kernel
def t93135 : CertTree := (.branch false t131091 [(2,t131092),(6,t131093),(8,t131094)])
theorem t93135_ok : checkTreeNode 12 85 11 [1,6,0,8,9,4,0,10,0,2,3] [] [] t93135 = true := by
  dsimp only [t93135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131091_ok,t131092_ok,t131093_ok,t131094_ok]
  decide +kernel
def t93134 : CertTree := (.branch false t131087 [(2,t131088),(7,t131089),(8,t131090)])
theorem t93134_ok : checkTreeNode 12 85 11 [1,6,0,8,9,4,10,0,0,2,3] [] [] t93134 = true := by
  dsimp only [t93134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131087_ok,t131088_ok,t131089_ok,t131090_ok]
  decide +kernel
def t93133 : CertTree := (.conflictDup 0 3 3 5)
theorem t93133_ok : checkTreeNode 12 85 11 [1,6,10,8,9,4,0,0,0,2,3] [] [] t93133 = true := by
  decide +kernel
def t93132 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t93132_ok : checkTreeNode 12 85 11 [1,6,0,8,9,4,0,0,0,2,3] [10] [] t93132 = true := by
  decide +kernel
def t93131 : CertTree := (.conflictDup 1 3 8 11)
theorem t93131_ok : checkTreeNode 12 85 11 [1,6,9,8,0,4,0,0,10,2,3] [] [] t93131 = true := by
  decide +kernel
def t93130 : CertTree := (.branch false t131083 [(4,t131084),(6,t131085),(8,t131086)])
theorem t93130_ok : checkTreeNode 12 85 11 [1,6,9,8,0,4,0,10,0,2,3] [] [] t93130 = true := by
  dsimp only [t93130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131083_ok,t131084_ok,t131085_ok,t131086_ok]
  decide +kernel
def t93129 : CertTree := (.branch false t131079 [(4,t131080),(7,t131081),(8,t131082)])
theorem t93129_ok : checkTreeNode 12 85 11 [1,6,9,8,0,4,10,0,0,2,3] [] [] t93129 = true := by
  dsimp only [t93129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131079_ok,t131080_ok,t131081_ok,t131082_ok]
  decide +kernel
def t93128 : CertTree := (.branch false t131075 [(6,t131076),(7,t131077),(8,t131078)])
theorem t93128_ok : checkTreeNode 12 85 11 [1,6,9,8,10,4,0,0,0,2,3] [] [] t93128 = true := by
  dsimp only [t93128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131075_ok,t131076_ok,t131077_ok,t131078_ok]
  decide +kernel
def t93127 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t93127_ok : checkTreeNode 12 85 11 [1,6,9,8,0,4,0,0,0,2,3] [10] [] t93127 = true := by
  decide +kernel
def t56524 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t56524_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,8,0,9,2,3] [] [] t56524 = true := by
  decide +kernel
def t56523 : CertTree := (.branch false t93187 [(2,t93188),(3,t93189),(4,t93190),(8,t93191)])
theorem t56523_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,8,9,0,2,3] [] [] t56523 = true := by
  dsimp only [t56523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93187_ok,t93188_ok,t93189_ok,t93190_ok,t93191_ok]
  decide +kernel
def t56522 : CertTree := (.branch false t93182 [(2,t93183),(3,t93184),(7,t93185),(8,t93186)])
theorem t56522_ok : checkTreeNode 12 85 10 [1,6,0,0,9,4,8,0,0,2,3] [] [] t56522 = true := by
  dsimp only [t56522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93182_ok,t93183_ok,t93184_ok,t93185_ok,t93186_ok]
  decide +kernel
def t56521 : CertTree := (.branch false t93177 [(2,t93178),(4,t93179),(7,t93180),(8,t93181)])
theorem t56521_ok : checkTreeNode 12 85 10 [1,6,0,9,0,4,8,0,0,2,3] [] [] t56521 = true := by
  dsimp only [t56521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93177_ok,t93178_ok,t93179_ok,t93180_ok,t93181_ok]
  decide +kernel
def t56520 : CertTree := (.branch false t93172 [(3,t93173),(4,t93174),(7,t93175),(8,t93176)])
theorem t56520_ok : checkTreeNode 12 85 10 [1,6,9,0,0,4,8,0,0,2,3] [] [] t56520 = true := by
  dsimp only [t56520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93172_ok,t93173_ok,t93174_ok,t93175_ok,t93176_ok]
  decide +kernel
def t56519 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t56519_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,8,0,0,2,3] [9] [] t56519 = true := by
  decide +kernel
def t56518 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t56518_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,0,0,9,2,3] [] [] t56518 = true := by
  decide +kernel
def t56517 : CertTree := (.branch false t93167 [(2,t93168),(3,t93169),(6,t93170),(8,t93171)])
theorem t56517_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,0,9,0,2,3] [] [] t56517 = true := by
  dsimp only [t56517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93167_ok,t93168_ok,t93169_ok,t93170_ok,t93171_ok]
  decide +kernel
def t56516 : CertTree := (.branch false t93162 [(2,t93163),(3,t93164),(7,t93165),(8,t93166)])
theorem t56516_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,9,0,0,2,3] [] [] t56516 = true := by
  dsimp only [t56516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93162_ok,t93163_ok,t93164_ok,t93165_ok,t93166_ok]
  decide +kernel
def t56515 : CertTree := (.branch false t93157 [(2,t93158),(6,t93159),(7,t93160),(8,t93161)])
theorem t56515_ok : checkTreeNode 12 85 10 [1,6,0,9,8,4,0,0,0,2,3] [] [] t56515 = true := by
  dsimp only [t56515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93157_ok,t93158_ok,t93159_ok,t93160_ok,t93161_ok]
  decide +kernel
def t56514 : CertTree := (.branch false t93152 [(3,t93153),(6,t93154),(7,t93155),(8,t93156)])
theorem t56514_ok : checkTreeNode 12 85 10 [1,6,9,0,8,4,0,0,0,2,3] [] [] t56514 = true := by
  dsimp only [t56514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93152_ok,t93153_ok,t93154_ok,t93155_ok,t93156_ok]
  decide +kernel
def t56513 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t56513_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,0,0,0,2,3] [9] [] t56513 = true := by
  decide +kernel
def t56512 : CertTree := (.branch false t93147 [(2,t93148),(4,t93149),(6,t93150),(7,t93151)])
theorem t56512_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,0,0,9,2,3] [] [] t56512 = true := by
  dsimp only [t56512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93147_ok,t93148_ok,t93149_ok,t93150_ok,t93151_ok]
  decide +kernel
def t56511 : CertTree := (.branch false t93142 [(2,t93143),(4,t93144),(6,t93145),(8,t93146)])
theorem t56511_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,0,9,0,2,3] [] [] t56511 = true := by
  dsimp only [t56511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93142_ok,t93143_ok,t93144_ok,t93145_ok,t93146_ok]
  decide +kernel
def t56510 : CertTree := (.branch false t93137 [(2,t93138),(4,t93139),(7,t93140),(8,t93141)])
theorem t56510_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,9,0,0,2,3] [] [] t56510 = true := by
  dsimp only [t56510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93137_ok,t93138_ok,t93139_ok,t93140_ok,t93141_ok]
  decide +kernel
def t56509 : CertTree := (.branch false t93132 [(2,t93133),(6,t93134),(7,t93135),(8,t93136)])
theorem t56509_ok : checkTreeNode 12 85 10 [1,6,0,8,9,4,0,0,0,2,3] [] [] t56509 = true := by
  dsimp only [t56509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93132_ok,t93133_ok,t93134_ok,t93135_ok,t93136_ok]
  decide +kernel
def t56508 : CertTree := (.branch false t93127 [(4,t93128),(6,t93129),(7,t93130),(8,t93131)])
theorem t56508_ok : checkTreeNode 12 85 10 [1,6,9,8,0,4,0,0,0,2,3] [] [] t56508 = true := by
  dsimp only [t56508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93127_ok,t93128_ok,t93129_ok,t93130_ok,t93131_ok]
  decide +kernel
def t56507 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t56507_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,0,0,0,2,3] [9] [] t56507 = true := by
  decide +kernel
def t30230 : CertTree := (.branch false t56519 [(2,t56520),(3,t56521),(4,t56522),(7,t56523),(8,t56524)])
theorem t30230_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,8,0,0,2,3] [] [] t30230 = true := by
  dsimp only [t30230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56519_ok,t56520_ok,t56521_ok,t56522_ok,t56523_ok,t56524_ok]
  decide +kernel
def t30229 : CertTree := (.branch false t56513 [(2,t56514),(3,t56515),(6,t56516),(7,t56517),(8,t56518)])
theorem t30229_ok : checkTreeNode 12 85 9 [1,6,0,0,8,4,0,0,0,2,3] [] [] t30229 = true := by
  dsimp only [t30229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56513_ok,t56514_ok,t56515_ok,t56516_ok,t56517_ok,t56518_ok]
  decide +kernel
def t30228 : CertTree := (.branch false t56507 [(2,t56508),(4,t56509),(6,t56510),(7,t56511),(8,t56512)])
theorem t30228_ok : checkTreeNode 12 85 9 [1,6,0,8,0,4,0,0,0,2,3] [] [] t30228 = true := by
  dsimp only [t30228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56507_ok,t56508_ok,t56509_ok,t56510_ok,t56511_ok,t56512_ok]
  decide +kernel
end Pure12L85
