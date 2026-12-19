import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209689 : CertTree := (.conflictDup 2 4 8 11)
theorem t209689_ok : checkTreeNode 12 85 16 [1,9,8,13,7,5,11,3,15,4,2] [] [] t209689 = true := by
  decide +kernel
def t209688 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209688_ok : checkTreeNode 12 85 16 [1,9,8,13,7,5,11,3,0,4,2] [15] [] t209688 = true := by
  decide +kernel
def t206117 : CertTree := (.branch false t209688 [(8,t209689)])
theorem t206117_ok : checkTreeNode 12 85 15 [1,9,8,13,7,5,11,3,0,4,2] [] [] t206117 = true := by
  dsimp only [t206117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209688_ok,t209689_ok]
  decide +kernel
def t206116 : CertTree := (.conflictDup 0 3 8 11)
theorem t206116_ok : checkTreeNode 12 85 15 [1,8,11,0,7,5,10,3,14,4,2] [] [] t206116 = true := by
  decide +kernel
def t206115 : CertTree := (.conflictDup 2 4 4 8)
theorem t206115_ok : checkTreeNode 12 85 15 [1,8,11,14,7,5,10,3,0,4,2] [] [] t206115 = true := by
  decide +kernel
def t206114 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206114_ok : checkTreeNode 12 85 15 [1,8,11,0,7,5,10,3,0,4,2] [14] [] t206114 = true := by
  decide +kernel
def t206113 : CertTree := (.conflictDup 1 3 7 10)
theorem t206113_ok : checkTreeNode 12 85 15 [1,9,12,7,0,5,8,3,14,4,2] [] [] t206113 = true := by
  decide +kernel
def t206112 : CertTree := (.conflictDup 2 4 4 6)
theorem t206112_ok : checkTreeNode 12 85 15 [1,9,12,7,14,5,8,3,0,4,2] [] [] t206112 = true := by
  decide +kernel
def t206111 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t206111_ok : checkTreeNode 12 85 15 [1,9,12,7,0,5,8,3,0,4,2] [14] [] t206111 = true := by
  decide +kernel
def t196657 : CertTree := (.conflictDup 5 8 8 11)
theorem t196657_ok : checkTreeNode 12 85 14 [1,9,0,8,7,5,11,3,13,4,2] [] [] t196657 = true := by
  decide +kernel
def t196656 : CertTree := (.conflictDup 0 3 4 7)
theorem t196656_ok : checkTreeNode 12 85 14 [1,9,13,8,7,5,11,3,0,4,2] [] [] t196656 = true := by
  decide +kernel
def t196655 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196655_ok : checkTreeNode 12 85 14 [1,9,0,8,7,5,11,3,0,4,2] [13] [] t196655 = true := by
  decide +kernel
def t196654 : CertTree := (.conflictDup 5 8 8 11)
theorem t196654_ok : checkTreeNode 12 85 14 [1,9,8,0,7,5,11,3,13,4,2] [] [] t196654 = true := by
  decide +kernel
def t196653 : CertTree := (.advance 6 8 t206117)
theorem t196653_ok : checkTreeNode 12 85 14 [1,9,8,13,7,5,11,3,0,4,2] [] [] t196653 = true := by
  dsimp only [t196653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206117_ok]
  decide +kernel
def t196652 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196652_ok : checkTreeNode 12 85 14 [1,9,8,0,7,5,11,3,0,4,2] [13] [] t196652 = true := by
  decide +kernel
def t196651 : CertTree := (.branch false t206114 [(3,t206115),(8,t206116)])
theorem t196651_ok : checkTreeNode 12 85 14 [1,8,11,0,7,5,10,3,0,4,2] [] [] t196651 = true := by
  dsimp only [t196651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206114_ok,t206115_ok,t206116_ok]
  decide +kernel
def t196650 : CertTree := (.conflictDup 5 8 8 11)
theorem t196650_ok : checkTreeNode 12 85 14 [1,8,0,10,7,5,11,3,13,4,2] [] [] t196650 = true := by
  decide +kernel
def t196649 : CertTree := (.conflictDup 2 4 4 7)
theorem t196649_ok : checkTreeNode 12 85 14 [1,8,13,10,7,5,11,3,0,4,2] [] [] t196649 = true := by
  decide +kernel
def t196648 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196648_ok : checkTreeNode 12 85 14 [1,8,0,10,7,5,11,3,0,4,2] [13] [] t196648 = true := by
  decide +kernel
def t196647 : CertTree := (.conflictDup 1 3 8 11)
theorem t196647_ok : checkTreeNode 12 85 14 [1,8,11,10,7,5,0,3,13,4,2] [] [] t196647 = true := by
  decide +kernel
def t196646 : CertTree := (.conflictDup 2 4 5 8)
theorem t196646_ok : checkTreeNode 12 85 14 [1,8,11,10,7,5,13,3,0,4,2] [] [] t196646 = true := by
  decide +kernel
def t196645 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196645_ok : checkTreeNode 12 85 14 [1,8,11,10,7,5,0,3,0,4,2] [13] [] t196645 = true := by
  decide +kernel
def t196644 : CertTree := (.branch false t206111 [(4,t206112),(8,t206113)])
theorem t196644_ok : checkTreeNode 12 85 14 [1,9,12,7,0,5,8,3,0,4,2] [] [] t196644 = true := by
  dsimp only [t196644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206111_ok,t206112_ok,t206113_ok]
  decide +kernel
def t196643 : CertTree := (.conflictDup 0 3 8 11)
theorem t196643_ok : checkTreeNode 12 85 14 [1,10,8,7,0,5,9,3,13,4,2] [] [] t196643 = true := by
  decide +kernel
def t196642 : CertTree := (.conflictDup 1 3 4 6)
theorem t196642_ok : checkTreeNode 12 85 14 [1,10,8,7,13,5,9,3,0,4,2] [] [] t196642 = true := by
  decide +kernel
def t196641 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196641_ok : checkTreeNode 12 85 14 [1,10,8,7,0,5,9,3,0,4,2] [13] [] t196641 = true := by
  decide +kernel
def t196640 : CertTree := (.conflictDup 5 8 8 10)
theorem t196640_ok : checkTreeNode 12 85 14 [1,7,0,11,10,5,9,3,13,4,2] [] [] t196640 = true := by
  decide +kernel
def t196639 : CertTree := (.conflictDup 2 4 4 7)
theorem t196639_ok : checkTreeNode 12 85 14 [1,7,13,11,10,5,9,3,0,4,2] [] [] t196639 = true := by
  decide +kernel
def t196638 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196638_ok : checkTreeNode 12 85 14 [1,7,0,11,10,5,9,3,0,4,2] [13] [] t196638 = true := by
  decide +kernel
def t196637 : CertTree := (.conflictDup 0 3 8 11)
theorem t196637_ok : checkTreeNode 12 85 14 [1,7,11,0,10,5,9,3,13,4,2] [] [] t196637 = true := by
  decide +kernel
def t196636 : CertTree := (.conflictDup 2 4 4 7)
theorem t196636_ok : checkTreeNode 12 85 14 [1,7,11,13,10,5,9,3,0,4,2] [] [] t196636 = true := by
  decide +kernel
def t196635 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196635_ok : checkTreeNode 12 85 14 [1,7,11,0,10,5,9,3,0,4,2] [13] [] t196635 = true := by
  decide +kernel
def t196634 : CertTree := (.conflictDup 5 8 8 10)
theorem t196634_ok : checkTreeNode 12 85 14 [1,7,0,10,11,5,9,3,13,4,2] [] [] t196634 = true := by
  decide +kernel
def t196633 : CertTree := (.conflictDup 0 3 3 5)
theorem t196633_ok : checkTreeNode 12 85 14 [1,7,13,10,11,5,9,3,0,4,2] [] [] t196633 = true := by
  decide +kernel
def t196632 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196632_ok : checkTreeNode 12 85 14 [1,7,0,10,11,5,9,3,0,4,2] [13] [] t196632 = true := by
  decide +kernel
def t196631 : CertTree := (.conflictDup 0 3 8 11)
theorem t196631_ok : checkTreeNode 12 85 14 [1,7,11,10,0,5,9,3,13,4,2] [] [] t196631 = true := by
  decide +kernel
def t196630 : CertTree := (.conflictDup 1 3 4 6)
theorem t196630_ok : checkTreeNode 12 85 14 [1,7,11,10,13,5,9,3,0,4,2] [] [] t196630 = true := by
  decide +kernel
def t196629 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196629_ok : checkTreeNode 12 85 14 [1,7,11,10,0,5,9,3,0,4,2] [13] [] t196629 = true := by
  decide +kernel
def t176572 : CertTree := (.branch false t196655 [(2,t196656),(8,t196657)])
theorem t176572_ok : checkTreeNode 12 85 13 [1,9,0,8,7,5,11,3,0,4,2] [] [] t176572 = true := by
  dsimp only [t176572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196655_ok,t196656_ok,t196657_ok]
  decide +kernel
def t176571 : CertTree := (.branch false t196652 [(3,t196653),(8,t196654)])
theorem t176571_ok : checkTreeNode 12 85 13 [1,9,8,0,7,5,11,3,0,4,2] [] [] t176571 = true := by
  dsimp only [t176571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196652_ok,t196653_ok,t196654_ok]
  decide +kernel
def t176570 : CertTree := (.advance 6 8 t196651)
theorem t176570_ok : checkTreeNode 12 85 13 [1,8,11,0,7,5,10,3,0,4,2] [] [] t176570 = true := by
  dsimp only [t176570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196651_ok]
  decide +kernel
def t176569 : CertTree := (.branch false t196648 [(2,t196649),(8,t196650)])
theorem t176569_ok : checkTreeNode 12 85 13 [1,8,0,10,7,5,11,3,0,4,2] [] [] t176569 = true := by
  dsimp only [t176569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196648_ok,t196649_ok,t196650_ok]
  decide +kernel
def t176568 : CertTree := (.branch false t196645 [(6,t196646),(8,t196647)])
theorem t176568_ok : checkTreeNode 12 85 13 [1,8,11,10,7,5,0,3,0,4,2] [] [] t176568 = true := by
  dsimp only [t176568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196645_ok,t196646_ok,t196647_ok]
  decide +kernel
def t176567 : CertTree := (.conflictDup 5 8 8 10)
theorem t176567_ok : checkTreeNode 12 85 13 [1,9,0,7,0,5,8,3,12,4,2] [] [] t176567 = true := by
  decide +kernel
def t176566 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34418820c2),(3,p 0x18c6)] [])
theorem t176566_ok : checkTreeNode 12 85 13 [1,9,0,7,12,5,8,3,0,4,2] [] [] t176566 = true := by
  decide +kernel
def t176565 : CertTree := (.advance 5 7 t196644)
theorem t176565_ok : checkTreeNode 12 85 13 [1,9,12,7,0,5,8,3,0,4,2] [] [] t176565 = true := by
  dsimp only [t176565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196644_ok]
  decide +kernel
def t176564 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176564_ok : checkTreeNode 12 85 13 [1,9,0,7,0,5,8,3,0,4,2] [12] [] t176564 = true := by
  decide +kernel
def t176563 : CertTree := (.conflictDup 5 7 8 10)
theorem t176563_ok : checkTreeNode 12 85 13 [1,9,0,7,8,5,11,3,12,4,2] [] [] t176563 = true := by
  decide +kernel
def t176562 : CertTree := (.conflictDup 2 4 5 8)
theorem t176562_ok : checkTreeNode 12 85 13 [1,9,12,7,8,5,11,3,0,4,2] [] [] t176562 = true := by
  decide +kernel
def t176561 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176561_ok : checkTreeNode 12 85 13 [1,9,0,7,8,5,11,3,0,4,2] [12] [] t176561 = true := by
  decide +kernel
def t176560 : CertTree := (.branch false t196641 [(4,t196642),(8,t196643)])
theorem t176560_ok : checkTreeNode 12 85 13 [1,10,8,7,0,5,9,3,0,4,2] [] [] t176560 = true := by
  dsimp only [t176560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196641_ok,t196642_ok,t196643_ok]
  decide +kernel
def t176559 : CertTree := (.conflictDup 0 3 8 11)
theorem t176559_ok : checkTreeNode 12 85 13 [1,9,8,7,0,5,11,3,12,4,2] [] [] t176559 = true := by
  decide +kernel
def t176558 : CertTree := (.conflictDup 3 5 5 8)
theorem t176558_ok : checkTreeNode 12 85 13 [1,9,8,7,12,5,11,3,0,4,2] [] [] t176558 = true := by
  decide +kernel
def t176557 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t176557_ok : checkTreeNode 12 85 13 [1,9,8,7,0,5,11,3,0,4,2] [12] [] t176557 = true := by
  decide +kernel
def t176556 : CertTree := (.conflictDup 5 7 8 10)
theorem t176556_ok : checkTreeNode 12 85 13 [1,8,0,7,10,5,11,3,12,4,2] [] [] t176556 = true := by
  decide +kernel
def t176555 : CertTree := (.conflictDup 2 4 5 8)
theorem t176555_ok : checkTreeNode 12 85 13 [1,8,12,7,10,5,11,3,0,4,2] [] [] t176555 = true := by
  decide +kernel
def t176554 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176554_ok : checkTreeNode 12 85 13 [1,8,0,7,10,5,11,3,0,4,2] [12] [] t176554 = true := by
  decide +kernel
def t176553 : CertTree := (.conflictDup 2 4 8 11)
theorem t176553_ok : checkTreeNode 12 85 13 [1,8,11,7,10,5,0,3,12,4,2] [] [] t176553 = true := by
  decide +kernel
def t176552 : CertTree := (.conflictDup 4 6 6 8)
theorem t176552_ok : checkTreeNode 12 85 13 [1,8,11,7,10,5,12,3,0,4,2] [] [] t176552 = true := by
  decide +kernel
def t176551 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176551_ok : checkTreeNode 12 85 13 [1,8,11,7,10,5,0,3,0,4,2] [12] [] t176551 = true := by
  decide +kernel
def t176550 : CertTree := (.conflictDup 2 4 8 11)
theorem t176550_ok : checkTreeNode 12 85 13 [1,9,7,11,8,5,0,3,12,4,2] [] [] t176550 = true := by
  decide +kernel
def t176549 : CertTree := (.conflictDup 0 3 5 7)
theorem t176549_ok : checkTreeNode 12 85 13 [1,9,7,11,8,5,12,3,0,4,2] [] [] t176549 = true := by
  decide +kernel
def t176548 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176548_ok : checkTreeNode 12 85 13 [1,9,7,11,8,5,0,3,0,4,2] [12] [] t176548 = true := by
  decide +kernel
def t176547 : CertTree := (.branch false t196638 [(2,t196639),(8,t196640)])
theorem t176547_ok : checkTreeNode 12 85 13 [1,7,0,11,10,5,9,3,0,4,2] [] [] t176547 = true := by
  dsimp only [t176547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196638_ok,t196639_ok,t196640_ok]
  decide +kernel
def t176546 : CertTree := (.branch false t196635 [(3,t196636),(8,t196637)])
theorem t176546_ok : checkTreeNode 12 85 13 [1,7,11,0,10,5,9,3,0,4,2] [] [] t176546 = true := by
  dsimp only [t176546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196635_ok,t196636_ok,t196637_ok]
  decide +kernel
def t176545 : CertTree := (.branch false t196632 [(2,t196633),(8,t196634)])
theorem t176545_ok : checkTreeNode 12 85 13 [1,7,0,10,11,5,9,3,0,4,2] [] [] t176545 = true := by
  dsimp only [t176545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196632_ok,t196633_ok,t196634_ok]
  decide +kernel
def t176544 : CertTree := (.branch false t196629 [(4,t196630),(8,t196631)])
theorem t176544_ok : checkTreeNode 12 85 13 [1,7,11,10,0,5,9,3,0,4,2] [] [] t176544 = true := by
  dsimp only [t176544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196629_ok,t196630_ok,t196631_ok]
  decide +kernel
def t176543 : CertTree := (.conflictDup 5 8 8 11)
theorem t176543_ok : checkTreeNode 12 85 13 [1,7,0,11,9,5,10,3,12,4,2] [] [] t176543 = true := by
  decide +kernel
def t176542 : CertTree := (.conflictDup 0 3 3 5)
theorem t176542_ok : checkTreeNode 12 85 13 [1,7,12,11,9,5,10,3,0,4,2] [] [] t176542 = true := by
  decide +kernel
def t176541 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176541_ok : checkTreeNode 12 85 13 [1,7,0,11,9,5,10,3,0,4,2] [12] [] t176541 = true := by
  decide +kernel
def t176540 : CertTree := (.conflictDup 0 3 8 11)
theorem t176540_ok : checkTreeNode 12 85 13 [1,7,10,11,9,5,0,3,12,4,2] [] [] t176540 = true := by
  decide +kernel
def t176539 : CertTree := (.conflictDup 3 5 5 8)
theorem t176539_ok : checkTreeNode 12 85 13 [1,7,10,11,9,5,12,3,0,4,2] [] [] t176539 = true := by
  decide +kernel
def t176538 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176538_ok : checkTreeNode 12 85 13 [1,7,10,11,9,5,0,3,0,4,2] [12] [] t176538 = true := by
  decide +kernel
def t176537 : CertTree := (.conflictDup 5 8 8 11)
theorem t176537_ok : checkTreeNode 12 85 13 [1,7,0,9,11,5,10,3,12,4,2] [] [] t176537 = true := by
  decide +kernel
def t176536 : CertTree := (.conflictDup 0 4 4 8)
theorem t176536_ok : checkTreeNode 12 85 13 [1,7,12,9,11,5,10,3,0,4,2] [] [] t176536 = true := by
  decide +kernel
def t176535 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176535_ok : checkTreeNode 12 85 13 [1,7,0,9,11,5,10,3,0,4,2] [12] [] t176535 = true := by
  decide +kernel
def t176534 : CertTree := (.conflictDup 0 3 8 11)
theorem t176534_ok : checkTreeNode 12 85 13 [1,7,10,9,11,5,0,3,12,4,2] [] [] t176534 = true := by
  decide +kernel
def t176533 : CertTree := (.conflictDup 3 5 5 8)
theorem t176533_ok : checkTreeNode 12 85 13 [1,7,10,9,11,5,12,3,0,4,2] [] [] t176533 = true := by
  decide +kernel
def t176532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176532_ok : checkTreeNode 12 85 13 [1,7,10,9,11,5,0,3,0,4,2] [12] [] t176532 = true := by
  decide +kernel
def t176531 : CertTree := (.conflictDup 5 8 8 11)
theorem t176531_ok : checkTreeNode 12 85 13 [1,7,9,11,0,5,10,3,12,4,2] [] [] t176531 = true := by
  decide +kernel
def t176530 : CertTree := (.conflictDup 1 4 4 7)
theorem t176530_ok : checkTreeNode 12 85 13 [1,7,9,11,12,5,10,3,0,4,2] [] [] t176530 = true := by
  decide +kernel
def t176529 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t176529_ok : checkTreeNode 12 85 13 [1,7,9,11,0,5,10,3,0,4,2] [12] [] t176529 = true := by
  decide +kernel
def t176528 : CertTree := (.conflictDup 1 3 8 10)
theorem t176528_ok : checkTreeNode 12 85 13 [1,7,9,11,10,5,0,3,12,4,2] [] [] t176528 = true := by
  decide +kernel
def t176527 : CertTree := (.conflictDup 4 6 6 8)
theorem t176527_ok : checkTreeNode 12 85 13 [1,7,9,11,10,5,12,3,0,4,2] [] [] t176527 = true := by
  decide +kernel
def t176526 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176526_ok : checkTreeNode 12 85 13 [1,7,9,11,10,5,0,3,0,4,2] [12] [] t176526 = true := by
  decide +kernel
def t143339 : CertTree := (.conflictDup 3 5 8 10)
theorem t143339_ok : checkTreeNode 12 85 12 [1,9,0,8,7,5,0,3,11,4,2] [] [] t143339 = true := by
  decide +kernel
def t143338 : CertTree := (.advance 4 6 t176572)
theorem t143338_ok : checkTreeNode 12 85 12 [1,9,0,8,7,5,11,3,0,4,2] [] [] t143338 = true := by
  dsimp only [t143338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176572_ok]
  decide +kernel
def t143337 : CertTree := (.conflictDup 1 3 3 6)
theorem t143337_ok : checkTreeNode 12 85 12 [1,9,11,8,7,5,0,3,0,4,2] [] [] t143337 = true := by
  decide +kernel
def t143336 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143336_ok : checkTreeNode 12 85 12 [1,9,0,8,7,5,0,3,0,4,2] [11] [] t143336 = true := by
  decide +kernel
def t143335 : CertTree := (.conflictDup 1 3 8 11)
theorem t143335_ok : checkTreeNode 12 85 12 [1,9,8,0,7,5,0,3,11,4,2] [] [] t143335 = true := by
  decide +kernel
def t143334 : CertTree := (.advance 4 6 t176571)
theorem t143334_ok : checkTreeNode 12 85 12 [1,9,8,0,7,5,11,3,0,4,2] [] [] t143334 = true := by
  dsimp only [t143334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176571_ok]
  decide +kernel
def t143333 : CertTree := (.conflictDup 0 3 3 5)
theorem t143333_ok : checkTreeNode 12 85 12 [1,9,8,11,7,5,0,3,0,4,2] [] [] t143333 = true := by
  decide +kernel
def t143332 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143332_ok : checkTreeNode 12 85 12 [1,9,8,0,7,5,0,3,0,4,2] [11] [] t143332 = true := by
  decide +kernel
def t143331 : CertTree := (.conflictDup 5 7 8 10)
theorem t143331_ok : checkTreeNode 12 85 12 [1,8,0,0,7,5,10,3,11,4,2] [] [] t143331 = true := by
  decide +kernel
def t143330 : CertTree := (.conflictDup 3 5 5 8)
theorem t143330_ok : checkTreeNode 12 85 12 [1,8,0,11,7,5,10,3,0,4,2] [] [] t143330 = true := by
  decide +kernel
def t143329 : CertTree := (.advance 4 6 t176570)
theorem t143329_ok : checkTreeNode 12 85 12 [1,8,11,0,7,5,10,3,0,4,2] [] [] t143329 = true := by
  dsimp only [t143329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176570_ok]
  decide +kernel
def t143328 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t143328_ok : checkTreeNode 12 85 12 [1,8,0,0,7,5,10,3,0,4,2] [11] [] t143328 = true := by
  decide +kernel
def t143327 : CertTree := (.conflictDup 3 5 8 11)
theorem t143327_ok : checkTreeNode 12 85 12 [1,8,0,10,7,5,0,3,11,4,2] [] [] t143327 = true := by
  decide +kernel
def t143326 : CertTree := (.advance 4 6 t176569)
theorem t143326_ok : checkTreeNode 12 85 12 [1,8,0,10,7,5,11,3,0,4,2] [] [] t143326 = true := by
  dsimp only [t143326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176569_ok]
  decide +kernel
def t143325 : CertTree := (.advance 4 6 t176568)
theorem t143325_ok : checkTreeNode 12 85 12 [1,8,11,10,7,5,0,3,0,4,2] [] [] t143325 = true := by
  dsimp only [t143325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176568_ok]
  decide +kernel
def t143324 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143324_ok : checkTreeNode 12 85 12 [1,8,0,10,7,5,0,3,0,4,2] [11] [] t143324 = true := by
  decide +kernel
def t143323 : CertTree := (.conflictDup 1 3 7 10)
theorem t143323_ok : checkTreeNode 12 85 12 [1,8,10,0,7,5,0,3,11,4,2] [] [] t143323 = true := by
  decide +kernel
def t143322 : CertTree := (.conflictDup 0 3 5 8)
theorem t143322_ok : checkTreeNode 12 85 12 [1,8,10,0,7,5,11,3,0,4,2] [] [] t143322 = true := by
  decide +kernel
def t143321 : CertTree := (.conflictDup 1 3 3 5)
theorem t143321_ok : checkTreeNode 12 85 12 [1,8,10,11,7,5,0,3,0,4,2] [] [] t143321 = true := by
  decide +kernel
def t143320 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143320_ok : checkTreeNode 12 85 12 [1,8,10,0,7,5,0,3,0,4,2] [11] [] t143320 = true := by
  decide +kernel
def t143319 : CertTree := (.branch false t176564 [(2,t176565),(4,t176566),(8,t176567)])
theorem t143319_ok : checkTreeNode 12 85 12 [1,9,0,7,0,5,8,3,0,4,2] [] [] t143319 = true := by
  dsimp only [t143319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176564_ok,t176565_ok,t176566_ok,t176567_ok]
  decide +kernel
def t143318 : CertTree := (.conflictDup 3 5 8 10)
theorem t143318_ok : checkTreeNode 12 85 12 [1,9,0,7,8,5,0,3,11,4,2] [] [] t143318 = true := by
  decide +kernel
def t143317 : CertTree := (.branch false t176561 [(2,t176562),(8,t176563)])
theorem t143317_ok : checkTreeNode 12 85 12 [1,9,0,7,8,5,11,3,0,4,2] [] [] t143317 = true := by
  dsimp only [t143317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176561_ok,t176562_ok,t176563_ok]
  decide +kernel
def t143316 : CertTree := (.conflictDup 1 3 3 6)
theorem t143316_ok : checkTreeNode 12 85 12 [1,9,11,7,8,5,0,3,0,4,2] [] [] t143316 = true := by
  decide +kernel
def t143315 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143315_ok : checkTreeNode 12 85 12 [1,9,0,7,8,5,0,3,0,4,2] [11] [] t143315 = true := by
  decide +kernel
def t143314 : CertTree := (.advance 6 8 t176560)
theorem t143314_ok : checkTreeNode 12 85 12 [1,10,8,7,0,5,9,3,0,4,2] [] [] t143314 = true := by
  dsimp only [t143314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176560_ok]
  decide +kernel
def t143313 : CertTree := (.conflictDup 1 3 8 11)
theorem t143313_ok : checkTreeNode 12 85 12 [1,9,8,7,0,5,0,3,11,4,2] [] [] t143313 = true := by
  decide +kernel
def t143312 : CertTree := (.branch false t176557 [(4,t176558),(8,t176559)])
theorem t143312_ok : checkTreeNode 12 85 12 [1,9,8,7,0,5,11,3,0,4,2] [] [] t143312 = true := by
  dsimp only [t143312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176557_ok,t176558_ok,t176559_ok]
  decide +kernel
def t143311 : CertTree := (.conflictDup 0 3 3 5)
theorem t143311_ok : checkTreeNode 12 85 12 [1,9,8,7,11,5,0,3,0,4,2] [] [] t143311 = true := by
  decide +kernel
def t143310 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143310_ok : checkTreeNode 12 85 12 [1,9,8,7,0,5,0,3,0,4,2] [11] [] t143310 = true := by
  decide +kernel
def t143309 : CertTree := (.conflictDup 5 7 8 10)
theorem t143309_ok : checkTreeNode 12 85 12 [1,8,0,7,0,5,10,3,11,4,2] [] [] t143309 = true := by
  decide +kernel
def t143308 : CertTree := (.conflictDup 3 5 5 8)
theorem t143308_ok : checkTreeNode 12 85 12 [1,8,0,7,11,5,10,3,0,4,2] [] [] t143308 = true := by
  decide +kernel
def t143307 : CertTree := (.conflictDup 2 4 5 8)
theorem t143307_ok : checkTreeNode 12 85 12 [1,8,11,7,0,5,10,3,0,4,2] [] [] t143307 = true := by
  decide +kernel
def t143306 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t143306_ok : checkTreeNode 12 85 12 [1,8,0,7,0,5,10,3,0,4,2] [11] [] t143306 = true := by
  decide +kernel
def t143305 : CertTree := (.conflictDup 3 5 8 11)
theorem t143305_ok : checkTreeNode 12 85 12 [1,8,0,7,10,5,0,3,11,4,2] [] [] t143305 = true := by
  decide +kernel
def t143304 : CertTree := (.branch false t176554 [(2,t176555),(8,t176556)])
theorem t143304_ok : checkTreeNode 12 85 12 [1,8,0,7,10,5,11,3,0,4,2] [] [] t143304 = true := by
  dsimp only [t143304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176554_ok,t176555_ok,t176556_ok]
  decide +kernel
def t143303 : CertTree := (.branch false t176551 [(6,t176552),(8,t176553)])
theorem t143303_ok : checkTreeNode 12 85 12 [1,8,11,7,10,5,0,3,0,4,2] [] [] t143303 = true := by
  dsimp only [t143303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176551_ok,t176552_ok,t176553_ok]
  decide +kernel
def t143302 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143302_ok : checkTreeNode 12 85 12 [1,8,0,7,10,5,0,3,0,4,2] [11] [] t143302 = true := by
  decide +kernel
def t143301 : CertTree := (.conflictDup 2 4 8 11)
theorem t143301_ok : checkTreeNode 12 85 12 [1,8,10,7,0,5,0,3,11,4,2] [] [] t143301 = true := by
  decide +kernel
def t143300 : CertTree := (.conflictDup 0 3 5 8)
theorem t143300_ok : checkTreeNode 12 85 12 [1,8,10,7,0,5,11,3,0,4,2] [] [] t143300 = true := by
  decide +kernel
def t143299 : CertTree := (.conflictDup 1 3 3 5)
theorem t143299_ok : checkTreeNode 12 85 12 [1,8,10,7,11,5,0,3,0,4,2] [] [] t143299 = true := by
  decide +kernel
def t143298 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143298_ok : checkTreeNode 12 85 12 [1,8,10,7,0,5,0,3,0,4,2] [11] [] t143298 = true := by
  decide +kernel
def t143297 : CertTree := (.conflictDup 0 3 8 11)
theorem t143297_ok : checkTreeNode 12 85 12 [1,9,7,0,8,5,0,3,11,4,2] [] [] t143297 = true := by
  decide +kernel
def t143296 : CertTree := (.conflictDup 1 3 5 7)
theorem t143296_ok : checkTreeNode 12 85 12 [1,9,7,0,8,5,11,3,0,4,2] [] [] t143296 = true := by
  decide +kernel
def t143295 : CertTree := (.branch false t176548 [(6,t176549),(8,t176550)])
theorem t143295_ok : checkTreeNode 12 85 12 [1,9,7,11,8,5,0,3,0,4,2] [] [] t143295 = true := by
  dsimp only [t143295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176548_ok,t176549_ok,t176550_ok]
  decide +kernel
def t143294 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143294_ok : checkTreeNode 12 85 12 [1,9,7,0,8,5,0,3,0,4,2] [11] [] t143294 = true := by
  decide +kernel
def t143293 : CertTree := (.conflictDup 0 3 8 11)
theorem t143293_ok : checkTreeNode 12 85 12 [1,9,7,8,0,5,0,3,11,4,2] [] [] t143293 = true := by
  decide +kernel
def t143292 : CertTree := (.conflictDup 1 3 5 7)
theorem t143292_ok : checkTreeNode 12 85 12 [1,9,7,8,0,5,11,3,0,4,2] [] [] t143292 = true := by
  decide +kernel
def t143291 : CertTree := (.conflictDup 1 3 4 6)
theorem t143291_ok : checkTreeNode 12 85 12 [1,9,7,8,11,5,0,3,0,4,2] [] [] t143291 = true := by
  decide +kernel
def t143290 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143290_ok : checkTreeNode 12 85 12 [1,9,7,8,0,5,0,3,0,4,2] [11] [] t143290 = true := by
  decide +kernel
def t143289 : CertTree := (.conflictDup 2 4 8 11)
theorem t143289_ok : checkTreeNode 12 85 12 [1,8,7,10,0,5,0,3,11,4,2] [] [] t143289 = true := by
  decide +kernel
def t143288 : CertTree := (.conflictDup 0 3 5 7)
theorem t143288_ok : checkTreeNode 12 85 12 [1,8,7,10,0,5,11,3,0,4,2] [] [] t143288 = true := by
  decide +kernel
def t143287 : CertTree := (.conflictDup 0 3 4 6)
theorem t143287_ok : checkTreeNode 12 85 12 [1,8,7,10,11,5,0,3,0,4,2] [] [] t143287 = true := by
  decide +kernel
def t143286 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143286_ok : checkTreeNode 12 85 12 [1,8,7,10,0,5,0,3,0,4,2] [11] [] t143286 = true := by
  decide +kernel
def t143285 : CertTree := (.conflictDup 5 8 8 11)
theorem t143285_ok : checkTreeNode 12 85 12 [1,7,0,0,10,5,9,3,11,4,2] [] [] t143285 = true := by
  decide +kernel
def t143284 : CertTree := (.advance 6 8 t176547)
theorem t143284_ok : checkTreeNode 12 85 12 [1,7,0,11,10,5,9,3,0,4,2] [] [] t143284 = true := by
  dsimp only [t143284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176547_ok]
  decide +kernel
def t143283 : CertTree := (.advance 6 8 t176546)
theorem t143283_ok : checkTreeNode 12 85 12 [1,7,11,0,10,5,9,3,0,4,2] [] [] t143283 = true := by
  dsimp only [t143283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176546_ok]
  decide +kernel
def t143282 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t143282_ok : checkTreeNode 12 85 12 [1,7,0,0,10,5,9,3,0,4,2] [11] [] t143282 = true := by
  decide +kernel
def t143281 : CertTree := (.conflictDup 5 8 8 11)
theorem t143281_ok : checkTreeNode 12 85 12 [1,7,0,10,0,5,9,3,11,4,2] [] [] t143281 = true := by
  decide +kernel
def t143280 : CertTree := (.advance 6 8 t176545)
theorem t143280_ok : checkTreeNode 12 85 12 [1,7,0,10,11,5,9,3,0,4,2] [] [] t143280 = true := by
  dsimp only [t143280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176545_ok]
  decide +kernel
def t143279 : CertTree := (.advance 6 8 t176544)
theorem t143279_ok : checkTreeNode 12 85 12 [1,7,11,10,0,5,9,3,0,4,2] [] [] t143279 = true := by
  dsimp only [t143279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176544_ok]
  decide +kernel
def t143278 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t143278_ok : checkTreeNode 12 85 12 [1,7,0,10,0,5,9,3,0,4,2] [11] [] t143278 = true := by
  decide +kernel
def t143277 : CertTree := (.conflictDup 5 7 8 10)
theorem t143277_ok : checkTreeNode 12 85 12 [1,7,0,0,9,5,10,3,11,4,2] [] [] t143277 = true := by
  decide +kernel
def t143276 : CertTree := (.branch false t176541 [(2,t176542),(8,t176543)])
theorem t143276_ok : checkTreeNode 12 85 12 [1,7,0,11,9,5,10,3,0,4,2] [] [] t143276 = true := by
  dsimp only [t143276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176541_ok,t176542_ok,t176543_ok]
  decide +kernel
def t143275 : CertTree := (.conflictDup 1 3 5 8)
theorem t143275_ok : checkTreeNode 12 85 12 [1,7,11,0,9,5,10,3,0,4,2] [] [] t143275 = true := by
  decide +kernel
def t143274 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t143274_ok : checkTreeNode 12 85 12 [1,7,0,0,9,5,10,3,0,4,2] [11] [] t143274 = true := by
  decide +kernel
def t143273 : CertTree := (.conflictDup 4 6 7 9)
theorem t143273_ok : checkTreeNode 12 85 12 [1,7,0,10,9,5,0,3,11,4,2] [] [] t143273 = true := by
  decide +kernel
def t143272 : CertTree := (.conflictDup 4 6 6 8)
theorem t143272_ok : checkTreeNode 12 85 12 [1,7,0,10,9,5,11,3,0,4,2] [] [] t143272 = true := by
  decide +kernel
def t143271 : CertTree := (.conflictDup 0 3 3 5)
theorem t143271_ok : checkTreeNode 12 85 12 [1,7,11,10,9,5,0,3,0,4,2] [] [] t143271 = true := by
  decide +kernel
def t143270 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143270_ok : checkTreeNode 12 85 12 [1,7,0,10,9,5,0,3,0,4,2] [11] [] t143270 = true := by
  decide +kernel
def t143269 : CertTree := (.conflictDup 1 3 8 11)
theorem t143269_ok : checkTreeNode 12 85 12 [1,7,10,0,9,5,0,3,11,4,2] [] [] t143269 = true := by
  decide +kernel
def t143268 : CertTree := (.conflictDup 4 6 6 8)
theorem t143268_ok : checkTreeNode 12 85 12 [1,7,10,0,9,5,11,3,0,4,2] [] [] t143268 = true := by
  decide +kernel
def t143267 : CertTree := (.branch false t176538 [(6,t176539),(8,t176540)])
theorem t143267_ok : checkTreeNode 12 85 12 [1,7,10,11,9,5,0,3,0,4,2] [] [] t143267 = true := by
  dsimp only [t143267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176538_ok,t176539_ok,t176540_ok]
  decide +kernel
def t143266 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143266_ok : checkTreeNode 12 85 12 [1,7,10,0,9,5,0,3,0,4,2] [11] [] t143266 = true := by
  decide +kernel
def t143265 : CertTree := (.conflictDup 5 7 8 10)
theorem t143265_ok : checkTreeNode 12 85 12 [1,7,0,9,0,5,10,3,11,4,2] [] [] t143265 = true := by
  decide +kernel
def t143264 : CertTree := (.branch false t176535 [(2,t176536),(8,t176537)])
theorem t143264_ok : checkTreeNode 12 85 12 [1,7,0,9,11,5,10,3,0,4,2] [] [] t143264 = true := by
  dsimp only [t143264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176535_ok,t176536_ok,t176537_ok]
  decide +kernel
def t143263 : CertTree := (.conflictDup 1 3 5 8)
theorem t143263_ok : checkTreeNode 12 85 12 [1,7,11,9,0,5,10,3,0,4,2] [] [] t143263 = true := by
  decide +kernel
def t143262 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t143262_ok : checkTreeNode 12 85 12 [1,7,0,9,0,5,10,3,0,4,2] [11] [] t143262 = true := by
  decide +kernel
def t143261 : CertTree := (.conflictDup 4 6 8 10)
theorem t143261_ok : checkTreeNode 12 85 12 [1,7,0,9,10,5,0,3,11,4,2] [] [] t143261 = true := by
  decide +kernel
def t143260 : CertTree := (.conflictDup 3 5 5 8)
theorem t143260_ok : checkTreeNode 12 85 12 [1,7,0,9,10,5,11,3,0,4,2] [] [] t143260 = true := by
  decide +kernel
def t143259 : CertTree := (.conflictDup 0 3 3 5)
theorem t143259_ok : checkTreeNode 12 85 12 [1,7,11,9,10,5,0,3,0,4,2] [] [] t143259 = true := by
  decide +kernel
def t143258 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t143258_ok : checkTreeNode 12 85 12 [1,7,0,9,10,5,0,3,0,4,2] [11] [] t143258 = true := by
  decide +kernel
def t143257 : CertTree := (.conflictDup 1 3 8 11)
theorem t143257_ok : checkTreeNode 12 85 12 [1,7,10,9,0,5,0,3,11,4,2] [] [] t143257 = true := by
  decide +kernel
def t143256 : CertTree := (.conflictDup 2 4 5 8)
theorem t143256_ok : checkTreeNode 12 85 12 [1,7,10,9,0,5,11,3,0,4,2] [] [] t143256 = true := by
  decide +kernel
def t143255 : CertTree := (.branch false t176532 [(6,t176533),(8,t176534)])
theorem t143255_ok : checkTreeNode 12 85 12 [1,7,10,9,11,5,0,3,0,4,2] [] [] t143255 = true := by
  dsimp only [t143255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176532_ok,t176533_ok,t176534_ok]
  decide +kernel
def t143254 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143254_ok : checkTreeNode 12 85 12 [1,7,10,9,0,5,0,3,0,4,2] [11] [] t143254 = true := by
  decide +kernel
def t143253 : CertTree := (.conflictDup 0 3 8 11)
theorem t143253_ok : checkTreeNode 12 85 12 [1,7,9,0,0,5,10,3,11,4,2] [] [] t143253 = true := by
  decide +kernel
def t143252 : CertTree := (.conflictDup 1 3 4 6)
theorem t143252_ok : checkTreeNode 12 85 12 [1,7,9,0,11,5,10,3,0,4,2] [] [] t143252 = true := by
  decide +kernel
def t143251 : CertTree := (.branch false t176529 [(4,t176530),(8,t176531)])
theorem t143251_ok : checkTreeNode 12 85 12 [1,7,9,11,0,5,10,3,0,4,2] [] [] t143251 = true := by
  dsimp only [t143251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176529_ok,t176530_ok,t176531_ok]
  decide +kernel
def t143250 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t143250_ok : checkTreeNode 12 85 12 [1,7,9,0,0,5,10,3,0,4,2] [11] [] t143250 = true := by
  decide +kernel
def t143249 : CertTree := (.conflictDup 0 3 8 11)
theorem t143249_ok : checkTreeNode 12 85 12 [1,7,9,0,10,5,0,3,11,4,2] [] [] t143249 = true := by
  decide +kernel
def t143248 : CertTree := (.conflictDup 1 3 5 7)
theorem t143248_ok : checkTreeNode 12 85 12 [1,7,9,0,10,5,11,3,0,4,2] [] [] t143248 = true := by
  decide +kernel
def t143247 : CertTree := (.branch false t176526 [(6,t176527),(8,t176528)])
theorem t143247_ok : checkTreeNode 12 85 12 [1,7,9,11,10,5,0,3,0,4,2] [] [] t143247 = true := by
  dsimp only [t143247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176526_ok,t176527_ok,t176528_ok]
  decide +kernel
def t143246 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143246_ok : checkTreeNode 12 85 12 [1,7,9,0,10,5,0,3,0,4,2] [11] [] t143246 = true := by
  decide +kernel
def t143245 : CertTree := (.conflictDup 0 3 8 11)
theorem t143245_ok : checkTreeNode 12 85 12 [1,7,9,10,0,5,0,3,11,4,2] [] [] t143245 = true := by
  decide +kernel
def t143244 : CertTree := (.conflictDup 2 4 5 8)
theorem t143244_ok : checkTreeNode 12 85 12 [1,7,9,10,0,5,11,3,0,4,2] [] [] t143244 = true := by
  decide +kernel
def t143243 : CertTree := (.conflictDup 1 3 4 6)
theorem t143243_ok : checkTreeNode 12 85 12 [1,7,9,10,11,5,0,3,0,4,2] [] [] t143243 = true := by
  decide +kernel
def t143242 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143242_ok : checkTreeNode 12 85 12 [1,7,9,10,0,5,0,3,0,4,2] [11] [] t143242 = true := by
  decide +kernel
def t104036 : CertTree := (.branch false t143336 [(2,t143337),(6,t143338),(8,t143339)])
theorem t104036_ok : checkTreeNode 12 85 11 [1,9,0,8,7,5,0,3,0,4,2] [] [] t104036 = true := by
  dsimp only [t104036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143336_ok,t143337_ok,t143338_ok,t143339_ok]
  decide +kernel
def t104035 : CertTree := (.branch false t143332 [(3,t143333),(6,t143334),(8,t143335)])
theorem t104035_ok : checkTreeNode 12 85 11 [1,9,8,0,7,5,0,3,0,4,2] [] [] t104035 = true := by
  dsimp only [t104035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143332_ok,t143333_ok,t143334_ok,t143335_ok]
  decide +kernel
def t104034 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t104034_ok : checkTreeNode 12 85 11 [1,8,0,0,7,5,0,3,10,4,2] [] [] t104034 = true := by
  decide +kernel
def t104033 : CertTree := (.branch false t143328 [(2,t143329),(3,t143330),(8,t143331)])
theorem t104033_ok : checkTreeNode 12 85 11 [1,8,0,0,7,5,10,3,0,4,2] [] [] t104033 = true := by
  dsimp only [t104033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143328_ok,t143329_ok,t143330_ok,t143331_ok]
  decide +kernel
def t104032 : CertTree := (.branch false t143324 [(2,t143325),(6,t143326),(8,t143327)])
theorem t104032_ok : checkTreeNode 12 85 11 [1,8,0,10,7,5,0,3,0,4,2] [] [] t104032 = true := by
  dsimp only [t104032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143324_ok,t143325_ok,t143326_ok,t143327_ok]
  decide +kernel
def t104031 : CertTree := (.branch false t143320 [(3,t143321),(6,t143322),(8,t143323)])
theorem t104031_ok : checkTreeNode 12 85 11 [1,8,10,0,7,5,0,3,0,4,2] [] [] t104031 = true := by
  dsimp only [t104031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143320_ok,t143321_ok,t143322_ok,t143323_ok]
  decide +kernel
def t104030 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t104030_ok : checkTreeNode 12 85 11 [1,8,0,0,7,5,0,3,0,4,2] [10] [] t104030 = true := by
  decide +kernel
def t104029 : CertTree := (.advance 6 8 t143319)
theorem t104029_ok : checkTreeNode 12 85 11 [1,9,0,7,0,5,8,3,0,4,2] [] [] t104029 = true := by
  dsimp only [t104029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143319_ok]
  decide +kernel
def t104028 : CertTree := (.branch false t143315 [(2,t143316),(6,t143317),(8,t143318)])
theorem t104028_ok : checkTreeNode 12 85 11 [1,9,0,7,8,5,0,3,0,4,2] [] [] t104028 = true := by
  dsimp only [t104028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143315_ok,t143316_ok,t143317_ok,t143318_ok]
  decide +kernel
def t104027 : CertTree := (.conflictDup 5 7 8 10)
theorem t104027_ok : checkTreeNode 12 85 11 [1,0,8,7,0,5,9,3,10,4,2] [] [] t104027 = true := by
  decide +kernel
def t104026 : CertTree := (.conflictDup 3 5 5 8)
theorem t104026_ok : checkTreeNode 12 85 11 [1,0,8,7,10,5,9,3,0,4,2] [] [] t104026 = true := by
  decide +kernel
def t104025 : CertTree := (.advance 0 2 t143314)
theorem t104025_ok : checkTreeNode 12 85 11 [1,10,8,7,0,5,9,3,0,4,2] [] [] t104025 = true := by
  dsimp only [t104025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143314_ok]
  decide +kernel
def t104024 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104024_ok : checkTreeNode 12 85 11 [1,0,8,7,0,5,9,3,0,4,2] [10] [] t104024 = true := by
  decide +kernel
def t104023 : CertTree := (.branch false t143310 [(4,t143311),(6,t143312),(8,t143313)])
theorem t104023_ok : checkTreeNode 12 85 11 [1,9,8,7,0,5,0,3,0,4,2] [] [] t104023 = true := by
  dsimp only [t104023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143310_ok,t143311_ok,t143312_ok,t143313_ok]
  decide +kernel
def t104022 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t104022_ok : checkTreeNode 12 85 11 [1,8,0,7,0,5,0,3,10,4,2] [] [] t104022 = true := by
  decide +kernel
def t104021 : CertTree := (.branch false t143306 [(2,t143307),(4,t143308),(8,t143309)])
theorem t104021_ok : checkTreeNode 12 85 11 [1,8,0,7,0,5,10,3,0,4,2] [] [] t104021 = true := by
  dsimp only [t104021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143306_ok,t143307_ok,t143308_ok,t143309_ok]
  decide +kernel
def t104020 : CertTree := (.branch false t143302 [(2,t143303),(6,t143304),(8,t143305)])
theorem t104020_ok : checkTreeNode 12 85 11 [1,8,0,7,10,5,0,3,0,4,2] [] [] t104020 = true := by
  dsimp only [t104020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143302_ok,t143303_ok,t143304_ok,t143305_ok]
  decide +kernel
def t104019 : CertTree := (.branch false t143298 [(4,t143299),(6,t143300),(8,t143301)])
theorem t104019_ok : checkTreeNode 12 85 11 [1,8,10,7,0,5,0,3,0,4,2] [] [] t104019 = true := by
  dsimp only [t104019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143298_ok,t143299_ok,t143300_ok,t143301_ok]
  decide +kernel
def t104018 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t104018_ok : checkTreeNode 12 85 11 [1,8,0,7,0,5,0,3,0,4,2] [10] [] t104018 = true := by
  decide +kernel
def t104017 : CertTree := (.conflictDup 5 8 8 11)
theorem t104017_ok : checkTreeNode 12 85 11 [1,0,7,0,9,5,8,3,10,4,2] [] [] t104017 = true := by
  decide +kernel
def t104016 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526122082),(2,p 0xa1082)] [])
theorem t104016_ok : checkTreeNode 12 85 11 [1,0,7,10,9,5,8,3,0,4,2] [] [] t104016 = true := by
  decide +kernel
def t104015 : CertTree := (.conflictDup 0 2 6 8)
theorem t104015_ok : checkTreeNode 12 85 11 [1,10,7,0,9,5,8,3,0,4,2] [] [] t104015 = true := by
  decide +kernel
def t104014 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104014_ok : checkTreeNode 12 85 11 [1,0,7,0,9,5,8,3,0,4,2] [10] [] t104014 = true := by
  decide +kernel
def t104013 : CertTree := (.conflictDup 5 7 8 10)
theorem t104013_ok : checkTreeNode 12 85 11 [1,0,7,0,8,5,9,3,10,4,2] [] [] t104013 = true := by
  decide +kernel
def t104012 : CertTree := (.conflictDup 2 4 5 8)
theorem t104012_ok : checkTreeNode 12 85 11 [1,0,7,10,8,5,9,3,0,4,2] [] [] t104012 = true := by
  decide +kernel
def t104011 : CertTree := (.conflictDup 1 3 5 8)
theorem t104011_ok : checkTreeNode 12 85 11 [1,10,7,0,8,5,9,3,0,4,2] [] [] t104011 = true := by
  decide +kernel
def t104010 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104010_ok : checkTreeNode 12 85 11 [1,0,7,0,8,5,9,3,0,4,2] [10] [] t104010 = true := by
  decide +kernel
def t104009 : CertTree := (.branch false t143294 [(3,t143295),(6,t143296),(8,t143297)])
theorem t104009_ok : checkTreeNode 12 85 11 [1,9,7,0,8,5,0,3,0,4,2] [] [] t104009 = true := by
  dsimp only [t104009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143294_ok,t143295_ok,t143296_ok,t143297_ok]
  decide +kernel
def t104008 : CertTree := (.conflictDup 5 7 8 10)
theorem t104008_ok : checkTreeNode 12 85 11 [1,0,7,8,0,5,9,3,10,4,2] [] [] t104008 = true := by
  decide +kernel
def t104007 : CertTree := (.conflictDup 2 4 4 6)
theorem t104007_ok : checkTreeNode 12 85 11 [1,0,7,8,10,5,9,3,0,4,2] [] [] t104007 = true := by
  decide +kernel
def t104006 : CertTree := (.conflictDup 1 3 5 8)
theorem t104006_ok : checkTreeNode 12 85 11 [1,10,7,8,0,5,9,3,0,4,2] [] [] t104006 = true := by
  decide +kernel
def t104005 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104005_ok : checkTreeNode 12 85 11 [1,0,7,8,0,5,9,3,0,4,2] [10] [] t104005 = true := by
  decide +kernel
def t104004 : CertTree := (.branch false t143290 [(4,t143291),(6,t143292),(8,t143293)])
theorem t104004_ok : checkTreeNode 12 85 11 [1,9,7,8,0,5,0,3,0,4,2] [] [] t104004 = true := by
  dsimp only [t104004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143290_ok,t143291_ok,t143292_ok,t143293_ok]
  decide +kernel
def t104003 : CertTree := (.conflictDup 0 3 8 11)
theorem t104003_ok : checkTreeNode 12 85 11 [1,8,7,0,0,5,0,3,10,4,2] [] [] t104003 = true := by
  decide +kernel
def t104002 : CertTree := (.conflictDup 1 3 5 7)
theorem t104002_ok : checkTreeNode 12 85 11 [1,8,7,0,0,5,10,3,0,4,2] [] [] t104002 = true := by
  decide +kernel
def t104001 : CertTree := (.conflictDup 1 3 4 6)
theorem t104001_ok : checkTreeNode 12 85 11 [1,8,7,0,10,5,0,3,0,4,2] [] [] t104001 = true := by
  decide +kernel
def t104000 : CertTree := (.branch false t143286 [(4,t143287),(6,t143288),(8,t143289)])
theorem t104000_ok : checkTreeNode 12 85 11 [1,8,7,10,0,5,0,3,0,4,2] [] [] t104000 = true := by
  dsimp only [t104000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143286_ok,t143287_ok,t143288_ok,t143289_ok]
  decide +kernel
def t103999 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103999_ok : checkTreeNode 12 85 11 [1,8,7,0,0,5,0,3,0,4,2] [10] [] t103999 = true := by
  decide +kernel
def t103998 : CertTree := (.conflictDup 5 7 8 10)
theorem t103998_ok : checkTreeNode 12 85 11 [1,7,0,0,0,5,9,3,10,4,2] [] [] t103998 = true := by
  decide +kernel
def t103997 : CertTree := (.branch false t143282 [(2,t143283),(3,t143284),(8,t143285)])
theorem t103997_ok : checkTreeNode 12 85 11 [1,7,0,0,10,5,9,3,0,4,2] [] [] t103997 = true := by
  dsimp only [t103997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143282_ok,t143283_ok,t143284_ok,t143285_ok]
  decide +kernel
def t103996 : CertTree := (.branch false t143278 [(2,t143279),(4,t143280),(8,t143281)])
theorem t103996_ok : checkTreeNode 12 85 11 [1,7,0,10,0,5,9,3,0,4,2] [] [] t103996 = true := by
  dsimp only [t103996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143278_ok,t143279_ok,t143280_ok,t143281_ok]
  decide +kernel
def t103995 : CertTree := (.conflictDup 1 3 5 8)
theorem t103995_ok : checkTreeNode 12 85 11 [1,7,10,0,0,5,9,3,0,4,2] [] [] t103995 = true := by
  decide +kernel
def t103994 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t103994_ok : checkTreeNode 12 85 11 [1,7,0,0,0,5,9,3,0,4,2] [10] [] t103994 = true := by
  decide +kernel
def t103993 : CertTree := (.conflictDup 4 6 8 10)
theorem t103993_ok : checkTreeNode 12 85 11 [1,7,0,0,9,5,0,3,10,4,2] [] [] t103993 = true := by
  decide +kernel
def t103992 : CertTree := (.branch false t143274 [(2,t143275),(3,t143276),(8,t143277)])
theorem t103992_ok : checkTreeNode 12 85 11 [1,7,0,0,9,5,10,3,0,4,2] [] [] t103992 = true := by
  dsimp only [t103992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143274_ok,t143275_ok,t143276_ok,t143277_ok]
  decide +kernel
def t103991 : CertTree := (.branch false t143270 [(2,t143271),(6,t143272),(8,t143273)])
theorem t103991_ok : checkTreeNode 12 85 11 [1,7,0,10,9,5,0,3,0,4,2] [] [] t103991 = true := by
  dsimp only [t103991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143270_ok,t143271_ok,t143272_ok,t143273_ok]
  decide +kernel
def t103990 : CertTree := (.branch false t143266 [(3,t143267),(6,t143268),(8,t143269)])
theorem t103990_ok : checkTreeNode 12 85 11 [1,7,10,0,9,5,0,3,0,4,2] [] [] t103990 = true := by
  dsimp only [t103990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143266_ok,t143267_ok,t143268_ok,t143269_ok]
  decide +kernel
def t103989 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103989_ok : checkTreeNode 12 85 11 [1,7,0,0,9,5,0,3,0,4,2] [10] [] t103989 = true := by
  decide +kernel
def t103988 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t103988_ok : checkTreeNode 12 85 11 [1,7,0,9,0,5,0,3,10,4,2] [] [] t103988 = true := by
  decide +kernel
def t103987 : CertTree := (.branch false t143262 [(2,t143263),(4,t143264),(8,t143265)])
theorem t103987_ok : checkTreeNode 12 85 11 [1,7,0,9,0,5,10,3,0,4,2] [] [] t103987 = true := by
  dsimp only [t103987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143262_ok,t143263_ok,t143264_ok,t143265_ok]
  decide +kernel
def t103986 : CertTree := (.branch false t143258 [(2,t143259),(6,t143260),(8,t143261)])
theorem t103986_ok : checkTreeNode 12 85 11 [1,7,0,9,10,5,0,3,0,4,2] [] [] t103986 = true := by
  dsimp only [t103986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143258_ok,t143259_ok,t143260_ok,t143261_ok]
  decide +kernel
def t103985 : CertTree := (.branch false t143254 [(4,t143255),(6,t143256),(8,t143257)])
theorem t103985_ok : checkTreeNode 12 85 11 [1,7,10,9,0,5,0,3,0,4,2] [] [] t103985 = true := by
  dsimp only [t103985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143254_ok,t143255_ok,t143256_ok,t143257_ok]
  decide +kernel
def t103984 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103984_ok : checkTreeNode 12 85 11 [1,7,0,9,0,5,0,3,0,4,2] [10] [] t103984 = true := by
  decide +kernel
def t103983 : CertTree := (.conflictDup 1 3 8 11)
theorem t103983_ok : checkTreeNode 12 85 11 [1,7,9,0,0,5,0,3,10,4,2] [] [] t103983 = true := by
  decide +kernel
def t103982 : CertTree := (.branch false t143250 [(3,t143251),(4,t143252),(8,t143253)])
theorem t103982_ok : checkTreeNode 12 85 11 [1,7,9,0,0,5,10,3,0,4,2] [] [] t103982 = true := by
  dsimp only [t103982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143250_ok,t143251_ok,t143252_ok,t143253_ok]
  decide +kernel
def t103981 : CertTree := (.branch false t143246 [(3,t143247),(6,t143248),(8,t143249)])
theorem t103981_ok : checkTreeNode 12 85 11 [1,7,9,0,10,5,0,3,0,4,2] [] [] t103981 = true := by
  dsimp only [t103981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143246_ok,t143247_ok,t143248_ok,t143249_ok]
  decide +kernel
def t103980 : CertTree := (.branch false t143242 [(4,t143243),(6,t143244),(8,t143245)])
theorem t103980_ok : checkTreeNode 12 85 11 [1,7,9,10,0,5,0,3,0,4,2] [] [] t103980 = true := by
  dsimp only [t103980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143242_ok,t143243_ok,t143244_ok,t143245_ok]
  decide +kernel
def t103979 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103979_ok : checkTreeNode 12 85 11 [1,7,9,0,0,5,0,3,0,4,2] [10] [] t103979 = true := by
  decide +kernel
def t66114 : CertTree := (.conflictDup 5 8 8 11)
theorem t66114_ok : checkTreeNode 12 85 10 [1,0,8,0,0,5,7,3,9,4,2] [] [] t66114 = true := by
  decide +kernel
def t66113 : CertTree := (.dual 9998 [(238,p 0x2e5a502d271693111c83162882),(714,p 0x2e5a502d2712930d1483122082),(1905,p 0x10840a1082)] [])
theorem t66113_ok : checkTreeNode 12 85 10 [1,0,8,0,9,5,7,3,0,4,2] [] [] t66113 = true := by
  decide +kernel
def t66112 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d2622414818a3122082),(1667,p 0x14a50a1082),(833,p 0xa1082)] [])
theorem t66112_ok : checkTreeNode 12 85 10 [1,0,8,9,0,5,7,3,0,4,2] [] [] t66112 = true := by
  decide +kernel
def t66111 : CertTree := (.conflictDup 0 2 6 8)
theorem t66111_ok : checkTreeNode 12 85 10 [1,9,8,0,0,5,7,3,0,4,2] [] [] t66111 = true := by
  decide +kernel
def t66110 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t66110_ok : checkTreeNode 12 85 10 [1,0,8,0,0,5,7,3,0,4,2] [9] [] t66110 = true := by
  decide +kernel
def t66109 : CertTree := (.conflictDup 3 5 8 11)
theorem t66109_ok : checkTreeNode 12 85 10 [1,0,0,8,7,5,0,3,9,4,2] [] [] t66109 = true := by
  decide +kernel
def t66108 : CertTree := (.conflictDup 4 6 6 8)
theorem t66108_ok : checkTreeNode 12 85 10 [1,0,0,8,7,5,9,3,0,4,2] [] [] t66108 = true := by
  decide +kernel
def t66107 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t66107_ok : checkTreeNode 12 85 10 [1,0,9,8,7,5,0,3,0,4,2] [] [] t66107 = true := by
  decide +kernel
def t66106 : CertTree := (.advance 0 2 t104036)
theorem t66106_ok : checkTreeNode 12 85 10 [1,9,0,8,7,5,0,3,0,4,2] [] [] t66106 = true := by
  dsimp only [t66106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104036_ok]
  decide +kernel
def t66105 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t66105_ok : checkTreeNode 12 85 10 [1,0,0,8,7,5,0,3,0,4,2] [9] [] t66105 = true := by
  decide +kernel
def t66104 : CertTree := (.conflictDup 4 6 7 9)
theorem t66104_ok : checkTreeNode 12 85 10 [1,0,8,0,7,5,0,3,9,4,2] [] [] t66104 = true := by
  decide +kernel
def t66103 : CertTree := (.conflictDup 4 6 6 8)
theorem t66103_ok : checkTreeNode 12 85 10 [1,0,8,0,7,5,9,3,0,4,2] [] [] t66103 = true := by
  decide +kernel
def t66102 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t66102_ok : checkTreeNode 12 85 10 [1,0,8,9,7,5,0,3,0,4,2] [] [] t66102 = true := by
  decide +kernel
def t66101 : CertTree := (.advance 0 2 t104035)
theorem t66101_ok : checkTreeNode 12 85 10 [1,9,8,0,7,5,0,3,0,4,2] [] [] t66101 = true := by
  dsimp only [t66101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104035_ok]
  decide +kernel
def t66100 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t66100_ok : checkTreeNode 12 85 10 [1,0,8,0,7,5,0,3,0,4,2] [9] [] t66100 = true := by
  decide +kernel
def t66099 : CertTree := (.branch false t104030 [(2,t104031),(3,t104032),(6,t104033),(8,t104034)])
theorem t66099_ok : checkTreeNode 12 85 10 [1,8,0,0,7,5,0,3,0,4,2] [] [] t66099 = true := by
  dsimp only [t66099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104030_ok,t104031_ok,t104032_ok,t104033_ok,t104034_ok]
  decide +kernel
def t66098 : CertTree := (.conflictDup 5 7 8 10)
theorem t66098_ok : checkTreeNode 12 85 10 [1,0,0,7,0,5,8,3,9,4,2] [] [] t66098 = true := by
  decide +kernel
def t66097 : CertTree := (.conflictDup 3 5 5 8)
theorem t66097_ok : checkTreeNode 12 85 10 [1,0,0,7,9,5,8,3,0,4,2] [] [] t66097 = true := by
  decide +kernel
def t66096 : CertTree := (.conflictDup 2 4 5 8)
theorem t66096_ok : checkTreeNode 12 85 10 [1,0,9,7,0,5,8,3,0,4,2] [] [] t66096 = true := by
  decide +kernel
def t66095 : CertTree := (.advance 0 2 t104029)
theorem t66095_ok : checkTreeNode 12 85 10 [1,9,0,7,0,5,8,3,0,4,2] [] [] t66095 = true := by
  dsimp only [t66095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104029_ok]
  decide +kernel
def t66094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t66094_ok : checkTreeNode 12 85 10 [1,0,0,7,0,5,8,3,0,4,2] [9] [] t66094 = true := by
  decide +kernel
def t66093 : CertTree := (.conflictDup 3 5 8 11)
theorem t66093_ok : checkTreeNode 12 85 10 [1,0,0,7,8,5,0,3,9,4,2] [] [] t66093 = true := by
  decide +kernel
def t66092 : CertTree := (.dual 9996 [(208,p 0x172d2816938b49879a3082),(625,p 0x172d2816938b4987922082),(1667,p 0x38a1082)] [])
theorem t66092_ok : checkTreeNode 12 85 10 [1,0,0,7,8,5,9,3,0,4,2] [] [] t66092 = true := by
  decide +kernel
def t66091 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t66091_ok : checkTreeNode 12 85 10 [1,0,9,7,8,5,0,3,0,4,2] [] [] t66091 = true := by
  decide +kernel
def t66090 : CertTree := (.advance 0 2 t104028)
theorem t66090_ok : checkTreeNode 12 85 10 [1,9,0,7,8,5,0,3,0,4,2] [] [] t66090 = true := by
  dsimp only [t66090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104028_ok]
  decide +kernel
def t66089 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t66089_ok : checkTreeNode 12 85 10 [1,0,0,7,8,5,0,3,0,4,2] [9] [] t66089 = true := by
  decide +kernel
def t66088 : CertTree := (.conflictDup 2 4 8 11)
theorem t66088_ok : checkTreeNode 12 85 10 [1,0,8,7,0,5,0,3,9,4,2] [] [] t66088 = true := by
  decide +kernel
def t66087 : CertTree := (.branch false t104024 [(1,t104025),(4,t104026),(8,t104027)])
theorem t66087_ok : checkTreeNode 12 85 10 [1,0,8,7,0,5,9,3,0,4,2] [] [] t66087 = true := by
  dsimp only [t66087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104024_ok,t104025_ok,t104026_ok,t104027_ok]
  decide +kernel
def t66086 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t66086_ok : checkTreeNode 12 85 10 [1,0,8,7,9,5,0,3,0,4,2] [] [] t66086 = true := by
  decide +kernel
def t66085 : CertTree := (.advance 0 2 t104023)
theorem t66085_ok : checkTreeNode 12 85 10 [1,9,8,7,0,5,0,3,0,4,2] [] [] t66085 = true := by
  dsimp only [t66085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104023_ok]
  decide +kernel
def t66084 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66084_ok : checkTreeNode 12 85 10 [1,0,8,7,0,5,0,3,0,4,2] [9] [] t66084 = true := by
  decide +kernel
def t66083 : CertTree := (.branch false t104018 [(2,t104019),(4,t104020),(6,t104021),(8,t104022)])
theorem t66083_ok : checkTreeNode 12 85 10 [1,8,0,7,0,5,0,3,0,4,2] [] [] t66083 = true := by
  dsimp only [t66083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104018_ok,t104019_ok,t104020_ok,t104021_ok,t104022_ok]
  decide +kernel
def t66082 : CertTree := (.conflictDup 5 7 8 10)
theorem t66082_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,8,3,9,4,2] [] [] t66082 = true := by
  decide +kernel
def t66081 : CertTree := (.branch false t104014 [(1,t104015),(3,t104016),(8,t104017)])
theorem t66081_ok : checkTreeNode 12 85 10 [1,0,7,0,9,5,8,3,0,4,2] [] [] t66081 = true := by
  dsimp only [t66081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104014_ok,t104015_ok,t104016_ok,t104017_ok]
  decide +kernel
def t66080 : CertTree := (.conflictDup 2 4 5 8)
theorem t66080_ok : checkTreeNode 12 85 10 [1,0,7,9,0,5,8,3,0,4,2] [] [] t66080 = true := by
  decide +kernel
def t66079 : CertTree := (.conflictDup 1 3 5 8)
theorem t66079_ok : checkTreeNode 12 85 10 [1,9,7,0,0,5,8,3,0,4,2] [] [] t66079 = true := by
  decide +kernel
def t66078 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t66078_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,8,3,0,4,2] [9] [] t66078 = true := by
  decide +kernel
def t66077 : CertTree := (.conflictDup 4 6 8 10)
theorem t66077_ok : checkTreeNode 12 85 10 [1,0,7,0,8,5,0,3,9,4,2] [] [] t66077 = true := by
  decide +kernel
def t66076 : CertTree := (.branch false t104010 [(1,t104011),(3,t104012),(8,t104013)])
theorem t66076_ok : checkTreeNode 12 85 10 [1,0,7,0,8,5,9,3,0,4,2] [] [] t66076 = true := by
  dsimp only [t66076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104010_ok,t104011_ok,t104012_ok,t104013_ok]
  decide +kernel
def t66075 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t66075_ok : checkTreeNode 12 85 10 [1,0,7,9,8,5,0,3,0,4,2] [] [] t66075 = true := by
  decide +kernel
def t66074 : CertTree := (.advance 0 2 t104009)
theorem t66074_ok : checkTreeNode 12 85 10 [1,9,7,0,8,5,0,3,0,4,2] [] [] t66074 = true := by
  dsimp only [t66074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104009_ok]
  decide +kernel
def t66073 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t66073_ok : checkTreeNode 12 85 10 [1,0,7,0,8,5,0,3,0,4,2] [9] [] t66073 = true := by
  decide +kernel
def t66072 : CertTree := (.conflictDup 2 4 8 11)
theorem t66072_ok : checkTreeNode 12 85 10 [1,0,7,8,0,5,0,3,9,4,2] [] [] t66072 = true := by
  decide +kernel
def t66071 : CertTree := (.branch false t104005 [(1,t104006),(4,t104007),(8,t104008)])
theorem t66071_ok : checkTreeNode 12 85 10 [1,0,7,8,0,5,9,3,0,4,2] [] [] t66071 = true := by
  dsimp only [t66071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104005_ok,t104006_ok,t104007_ok,t104008_ok]
  decide +kernel
def t66070 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t66070_ok : checkTreeNode 12 85 10 [1,0,7,8,9,5,0,3,0,4,2] [] [] t66070 = true := by
  decide +kernel
def t66069 : CertTree := (.advance 0 2 t104004)
theorem t66069_ok : checkTreeNode 12 85 10 [1,9,7,8,0,5,0,3,0,4,2] [] [] t66069 = true := by
  dsimp only [t66069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104004_ok]
  decide +kernel
def t66068 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66068_ok : checkTreeNode 12 85 10 [1,0,7,8,0,5,0,3,0,4,2] [9] [] t66068 = true := by
  decide +kernel
def t66067 : CertTree := (.branch false t103999 [(3,t104000),(4,t104001),(6,t104002),(8,t104003)])
theorem t66067_ok : checkTreeNode 12 85 10 [1,8,7,0,0,5,0,3,0,4,2] [] [] t66067 = true := by
  dsimp only [t66067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103999_ok,t104000_ok,t104001_ok,t104002_ok,t104003_ok]
  decide +kernel
def t66066 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t66066_ok : checkTreeNode 12 85 10 [1,7,0,0,0,5,0,3,9,4,2] [] [] t66066 = true := by
  decide +kernel
def t66065 : CertTree := (.branch false t103994 [(2,t103995),(3,t103996),(4,t103997),(8,t103998)])
theorem t66065_ok : checkTreeNode 12 85 10 [1,7,0,0,0,5,9,3,0,4,2] [] [] t66065 = true := by
  dsimp only [t66065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103994_ok,t103995_ok,t103996_ok,t103997_ok,t103998_ok]
  decide +kernel
def t66064 : CertTree := (.branch false t103989 [(2,t103990),(3,t103991),(6,t103992),(8,t103993)])
theorem t66064_ok : checkTreeNode 12 85 10 [1,7,0,0,9,5,0,3,0,4,2] [] [] t66064 = true := by
  dsimp only [t66064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103989_ok,t103990_ok,t103991_ok,t103992_ok,t103993_ok]
  decide +kernel
def t66063 : CertTree := (.branch false t103984 [(2,t103985),(4,t103986),(6,t103987),(8,t103988)])
theorem t66063_ok : checkTreeNode 12 85 10 [1,7,0,9,0,5,0,3,0,4,2] [] [] t66063 = true := by
  dsimp only [t66063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103984_ok,t103985_ok,t103986_ok,t103987_ok,t103988_ok]
  decide +kernel
def t66062 : CertTree := (.branch false t103979 [(3,t103980),(4,t103981),(6,t103982),(8,t103983)])
theorem t66062_ok : checkTreeNode 12 85 10 [1,7,9,0,0,5,0,3,0,4,2] [] [] t66062 = true := by
  dsimp only [t66062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103979_ok,t103980_ok,t103981_ok,t103982_ok,t103983_ok]
  decide +kernel
def t66061 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t66061_ok : checkTreeNode 12 85 10 [1,7,0,0,0,5,0,3,0,4,2] [9] [] t66061 = true := by
  decide +kernel
def t35492 : CertTree := (.conflictDup 5 7 8 10)
theorem t35492_ok : checkTreeNode 12 85 9 [1,0,0,0,0,5,7,3,8,4,2] [] [] t35492 = true := by
  decide +kernel
def t35491 : CertTree := (.dual 10003 [(185,p 0xb96940b49c5a4c2d252289a3082),(556,p 0xb96940b49c5a4c2525226962882),(370,p 0x1238a1082),(1482,p 0x38a1082)] [])
theorem t35491_ok : checkTreeNode 12 85 9 [1,0,0,0,8,5,7,3,0,4,2] [] [] t35491 = true := by
  decide +kernel
def t35490 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t35490_ok : checkTreeNode 12 85 9 [1,0,0,8,0,5,7,3,0,4,2] [] [] t35490 = true := by
  decide +kernel
def t35489 : CertTree := (.branch false t66110 [(1,t66111),(3,t66112),(4,t66113),(8,t66114)])
theorem t35489_ok : checkTreeNode 12 85 9 [1,0,8,0,0,5,7,3,0,4,2] [] [] t35489 = true := by
  dsimp only [t35489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66110_ok,t66111_ok,t66112_ok,t66113_ok,t66114_ok]
  decide +kernel
def t35488 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c44f2c418820c2),(3334,p 0x59218c6),(833,p 0x18c6)] [])
theorem t35488_ok : checkTreeNode 12 85 9 [1,8,0,0,0,5,7,3,0,4,2] [] [] t35488 = true := by
  decide +kernel
def t35487 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t35487_ok : checkTreeNode 12 85 9 [1,0,0,0,0,5,7,3,0,4,2] [8] [] t35487 = true := by
  decide +kernel
def t35486 : CertTree := (.conflictDup 4 6 8 10)
theorem t35486_ok : checkTreeNode 12 85 9 [1,0,0,0,7,5,0,3,8,4,2] [] [] t35486 = true := by
  decide +kernel
def t35485 : CertTree := (.dual 10003 [(185,p 0xb96940b49c5a4c2d252289a3082),(556,p 0xb96940b49c5a4c2525226962882),(370,p 0x1238a1082),(1482,p 0x38a1082)] [])
theorem t35485_ok : checkTreeNode 12 85 9 [1,0,0,0,7,5,8,3,0,4,2] [] [] t35485 = true := by
  decide +kernel
def t35484 : CertTree := (.branch false t66105 [(1,t66106),(2,t66107),(6,t66108),(8,t66109)])
theorem t35484_ok : checkTreeNode 12 85 9 [1,0,0,8,7,5,0,3,0,4,2] [] [] t35484 = true := by
  dsimp only [t35484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66105_ok,t66106_ok,t66107_ok,t66108_ok,t66109_ok]
  decide +kernel
def t35483 : CertTree := (.branch false t66100 [(1,t66101),(3,t66102),(6,t66103),(8,t66104)])
theorem t35483_ok : checkTreeNode 12 85 9 [1,0,8,0,7,5,0,3,0,4,2] [] [] t35483 = true := by
  dsimp only [t35483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66100_ok,t66101_ok,t66102_ok,t66103_ok,t66104_ok]
  decide +kernel
def t35482 : CertTree := (.advance 0 2 t66099)
theorem t35482_ok : checkTreeNode 12 85 9 [1,8,0,0,7,5,0,3,0,4,2] [] [] t35482 = true := by
  dsimp only [t35482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66099_ok]
  decide +kernel
def t35481 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t35481_ok : checkTreeNode 12 85 9 [1,0,0,0,7,5,0,3,0,4,2] [8] [] t35481 = true := by
  decide +kernel
def t35480 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t35480_ok : checkTreeNode 12 85 9 [1,0,0,7,0,5,0,3,8,4,2] [] [] t35480 = true := by
  decide +kernel
def t35479 : CertTree := (.branch false t66094 [(1,t66095),(2,t66096),(4,t66097),(8,t66098)])
theorem t35479_ok : checkTreeNode 12 85 9 [1,0,0,7,0,5,8,3,0,4,2] [] [] t35479 = true := by
  dsimp only [t35479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66094_ok,t66095_ok,t66096_ok,t66097_ok,t66098_ok]
  decide +kernel
def t35478 : CertTree := (.branch false t66089 [(1,t66090),(2,t66091),(6,t66092),(8,t66093)])
theorem t35478_ok : checkTreeNode 12 85 9 [1,0,0,7,8,5,0,3,0,4,2] [] [] t35478 = true := by
  dsimp only [t35478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66089_ok,t66090_ok,t66091_ok,t66092_ok,t66093_ok]
  decide +kernel
def t35477 : CertTree := (.branch false t66084 [(1,t66085),(4,t66086),(6,t66087),(8,t66088)])
theorem t35477_ok : checkTreeNode 12 85 9 [1,0,8,7,0,5,0,3,0,4,2] [] [] t35477 = true := by
  dsimp only [t35477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66084_ok,t66085_ok,t66086_ok,t66087_ok,t66088_ok]
  decide +kernel
def t35476 : CertTree := (.advance 0 2 t66083)
theorem t35476_ok : checkTreeNode 12 85 9 [1,8,0,7,0,5,0,3,0,4,2] [] [] t35476 = true := by
  dsimp only [t35476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66083_ok]
  decide +kernel
def t35475 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35475_ok : checkTreeNode 12 85 9 [1,0,0,7,0,5,0,3,0,4,2] [8] [] t35475 = true := by
  decide +kernel
def t35474 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t35474_ok : checkTreeNode 12 85 9 [1,0,7,0,0,5,0,3,8,4,2] [] [] t35474 = true := by
  decide +kernel
def t35473 : CertTree := (.branch false t66078 [(1,t66079),(3,t66080),(4,t66081),(8,t66082)])
theorem t35473_ok : checkTreeNode 12 85 9 [1,0,7,0,0,5,8,3,0,4,2] [] [] t35473 = true := by
  dsimp only [t35473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66078_ok,t66079_ok,t66080_ok,t66081_ok,t66082_ok]
  decide +kernel
def t35472 : CertTree := (.branch false t66073 [(1,t66074),(3,t66075),(6,t66076),(8,t66077)])
theorem t35472_ok : checkTreeNode 12 85 9 [1,0,7,0,8,5,0,3,0,4,2] [] [] t35472 = true := by
  dsimp only [t35472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66073_ok,t66074_ok,t66075_ok,t66076_ok,t66077_ok]
  decide +kernel
def t35471 : CertTree := (.branch false t66068 [(1,t66069),(4,t66070),(6,t66071),(8,t66072)])
theorem t35471_ok : checkTreeNode 12 85 9 [1,0,7,8,0,5,0,3,0,4,2] [] [] t35471 = true := by
  dsimp only [t35471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66068_ok,t66069_ok,t66070_ok,t66071_ok,t66072_ok]
  decide +kernel
def t35470 : CertTree := (.advance 0 2 t66067)
theorem t35470_ok : checkTreeNode 12 85 9 [1,8,7,0,0,5,0,3,0,4,2] [] [] t35470 = true := by
  dsimp only [t35470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66067_ok]
  decide +kernel
def t35469 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t35469_ok : checkTreeNode 12 85 9 [1,0,7,0,0,5,0,3,0,4,2] [8] [] t35469 = true := by
  decide +kernel
def t35468 : CertTree := (.branch false t66061 [(2,t66062),(3,t66063),(4,t66064),(6,t66065),(8,t66066)])
theorem t35468_ok : checkTreeNode 12 85 9 [1,7,0,0,0,5,0,3,0,4,2] [] [] t35468 = true := by
  dsimp only [t35468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66061_ok,t66062_ok,t66063_ok,t66064_ok,t66065_ok,t66066_ok]
  decide +kernel
def t17953 : CertTree := (.dual 10001 [(1667,p 0x4c839869a48e1882),(833,p 0x3c739869a48e1882)] [])
theorem t17953_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,0,3,7,4,2] [] [] t17953 = true := by
  decide +kernel
def t17952 : CertTree := (.branch false t35487 [(1,t35488),(2,t35489),(3,t35490),(4,t35491),(8,t35492)])
theorem t17952_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,7,3,0,4,2] [] [] t17952 = true := by
  dsimp only [t17952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35487_ok,t35488_ok,t35489_ok,t35490_ok,t35491_ok,t35492_ok]
  decide +kernel
def t17951 : CertTree := (.branch false t35481 [(1,t35482),(2,t35483),(3,t35484),(6,t35485),(8,t35486)])
theorem t17951_ok : checkTreeNode 12 85 8 [1,0,0,0,7,5,0,3,0,4,2] [] [] t17951 = true := by
  dsimp only [t17951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35481_ok,t35482_ok,t35483_ok,t35484_ok,t35485_ok,t35486_ok]
  decide +kernel
def t17950 : CertTree := (.branch false t35475 [(1,t35476),(2,t35477),(4,t35478),(6,t35479),(8,t35480)])
theorem t17950_ok : checkTreeNode 12 85 8 [1,0,0,7,0,5,0,3,0,4,2] [] [] t17950 = true := by
  dsimp only [t17950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35475_ok,t35476_ok,t35477_ok,t35478_ok,t35479_ok,t35480_ok]
  decide +kernel
def t17949 : CertTree := (.branch false t35469 [(1,t35470),(3,t35471),(4,t35472),(6,t35473),(8,t35474)])
theorem t17949_ok : checkTreeNode 12 85 8 [1,0,7,0,0,5,0,3,0,4,2] [] [] t17949 = true := by
  dsimp only [t17949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35469_ok,t35470_ok,t35471_ok,t35472_ok,t35473_ok,t35474_ok]
  decide +kernel
def t17948 : CertTree := (.advance 0 2 t35468)
theorem t17948_ok : checkTreeNode 12 85 8 [1,7,0,0,0,5,0,3,0,4,2] [] [] t17948 = true := by
  dsimp only [t17948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35468_ok]
  decide +kernel
def t17947 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t17947_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,0,3,0,4,2] [7] [] t17947 = true := by
  decide +kernel
def t8414 : CertTree := (.branch false t17947 [(1,t17948),(2,t17949),(3,t17950),(4,t17951),(6,t17952),(8,t17953)])
theorem t8414_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,0,3,0,4,2] [] [] t8414 = true := by
  dsimp only [t8414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17947_ok,t17948_ok,t17949_ok,t17950_ok,t17951_ok,t17952_ok,t17953_ok]
  decide +kernel
def t3178 : CertTree := (.advance 9 11 t8414)
theorem t3178_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,0,3,0,4,2] [] [] t3178 = true := by
  dsimp only [t3178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8414_ok]
  decide +kernel
end Pure12L85
