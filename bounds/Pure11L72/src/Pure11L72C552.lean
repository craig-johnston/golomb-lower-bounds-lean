import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223946 : CertTree := (.conflictDup 1 5 6 10)
theorem t223946_ok : checkTreeNode 11 72 15 [2,1,14,8,7,5,11,6,4,9] [] [] t223946 = true := by
  decide +kernel
def t223945 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223945_ok : checkTreeNode 11 72 15 [2,1,0,8,7,5,11,6,4,9] [14] [] t223945 = true := by
  decide +kernel
def t215506 : CertTree := (.branch false t223945 [(2,t223946)])
theorem t215506_ok : checkTreeNode 11 72 14 [2,1,0,8,7,5,11,6,4,9] [] [] t215506 = true := by
  dsimp only [t215506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223945_ok,t223946_ok]
  decide +kernel
def t198264 : CertTree := (.conflictDup 4 6 7 10)
theorem t198264_ok : checkTreeNode 11 72 13 [2,1,0,9,12,5,8,7,4,6] [] [] t198264 = true := by
  decide +kernel
def t198263 : CertTree := (.conflictDup 0 3 6 8)
theorem t198263_ok : checkTreeNode 11 72 13 [2,1,12,9,0,5,8,7,4,6] [] [] t198263 = true := by
  decide +kernel
def t198262 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198262_ok : checkTreeNode 11 72 13 [2,1,0,9,0,5,8,7,4,6] [12] [] t198262 = true := by
  decide +kernel
def t198261 : CertTree := (.conflictDup 3 5 6 9)
theorem t198261_ok : checkTreeNode 11 72 13 [2,1,0,12,8,5,9,7,4,6] [] [] t198261 = true := by
  decide +kernel
def t198260 : CertTree := (.conflictDup 1 3 4 6)
theorem t198260_ok : checkTreeNode 11 72 13 [2,1,12,0,8,5,9,7,4,6] [] [] t198260 = true := by
  decide +kernel
def t198259 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t198259_ok : checkTreeNode 11 72 13 [2,1,0,0,8,5,9,7,4,6] [12] [] t198259 = true := by
  decide +kernel
def t198258 : CertTree := (.conflictDup 4 6 7 10)
theorem t198258_ok : checkTreeNode 11 72 13 [2,1,0,8,12,5,9,7,4,6] [] [] t198258 = true := by
  decide +kernel
def t198257 : CertTree := (.conflictDup 2 4 6 9)
theorem t198257_ok : checkTreeNode 11 72 13 [2,1,12,8,0,5,9,7,4,6] [] [] t198257 = true := by
  decide +kernel
def t198256 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198256_ok : checkTreeNode 11 72 13 [2,1,0,8,0,5,9,7,4,6] [12] [] t198256 = true := by
  decide +kernel
def t198255 : CertTree := (.conflictDup 4 6 7 10)
theorem t198255_ok : checkTreeNode 11 72 13 [2,1,0,8,12,5,9,6,4,7] [] [] t198255 = true := by
  decide +kernel
def t198254 : CertTree := (.conflictDup 0 3 6 8)
theorem t198254_ok : checkTreeNode 11 72 13 [2,1,12,8,0,5,9,6,4,7] [] [] t198254 = true := by
  decide +kernel
def t198253 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198253_ok : checkTreeNode 11 72 13 [2,1,0,8,0,5,9,6,4,7] [12] [] t198253 = true := by
  decide +kernel
def t198252 : CertTree := (.advance 8 10 t215506)
theorem t198252_ok : checkTreeNode 11 72 13 [2,1,0,8,7,5,11,6,4,9] [] [] t198252 = true := by
  dsimp only [t198252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215506_ok]
  decide +kernel
def t170595 : CertTree := (.branch false t198262 [(2,t198263),(4,t198264)])
theorem t170595_ok : checkTreeNode 11 72 12 [2,1,0,9,0,5,8,7,4,6] [] [] t170595 = true := by
  dsimp only [t170595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198262_ok,t198263_ok,t198264_ok]
  decide +kernel
def t170594 : CertTree := (.branch false t198259 [(2,t198260),(3,t198261)])
theorem t170594_ok : checkTreeNode 11 72 12 [2,1,0,0,8,5,9,7,4,6] [] [] t170594 = true := by
  dsimp only [t170594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198259_ok,t198260_ok,t198261_ok]
  decide +kernel
def t170593 : CertTree := (.branch false t198256 [(2,t198257),(4,t198258)])
theorem t170593_ok : checkTreeNode 11 72 12 [2,1,0,8,0,5,9,7,4,6] [] [] t170593 = true := by
  dsimp only [t170593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198256_ok,t198257_ok,t198258_ok]
  decide +kernel
def t170592 : CertTree := (.conflictDup 3 6 6 9)
theorem t170592_ok : checkTreeNode 11 72 12 [2,1,0,9,8,5,7,11,4,6] [] [] t170592 = true := by
  decide +kernel
def t170591 : CertTree := (.conflictDup 1 3 5 7)
theorem t170591_ok : checkTreeNode 11 72 12 [2,1,11,9,8,5,7,0,4,6] [] [] t170591 = true := by
  decide +kernel
def t170590 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170590_ok : checkTreeNode 11 72 12 [2,1,0,9,8,5,7,0,4,6] [11] [] t170590 = true := by
  decide +kernel
def t170589 : CertTree := (.conflictDup 3 5 7 10)
theorem t170589_ok : checkTreeNode 11 72 12 [2,1,0,8,11,5,7,9,4,6] [] [] t170589 = true := by
  decide +kernel
def t170588 : CertTree := (.conflictDup 2 4 7 10)
theorem t170588_ok : checkTreeNode 11 72 12 [2,1,11,8,0,5,7,9,4,6] [] [] t170588 = true := by
  decide +kernel
def t170587 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170587_ok : checkTreeNode 11 72 12 [2,1,0,8,0,5,7,9,4,6] [11] [] t170587 = true := by
  decide +kernel
def t170586 : CertTree := (.conflictDup 4 7 7 10)
theorem t170586_ok : checkTreeNode 11 72 12 [2,1,0,8,9,5,7,11,4,6] [] [] t170586 = true := by
  decide +kernel
def t170585 : CertTree := (.conflictDup 1 3 5 7)
theorem t170585_ok : checkTreeNode 11 72 12 [2,1,11,8,9,5,7,0,4,6] [] [] t170585 = true := by
  decide +kernel
def t170584 : CertTree := (.dual 9999 [(833,p 0x54a41c4a0c24418820c2),(1667,p 0x4a101c318818c2)] [])
theorem t170584_ok : checkTreeNode 11 72 12 [2,1,0,8,9,5,7,0,4,6] [11] [] t170584 = true := by
  decide +kernel
def t170583 : CertTree := (.conflictDup 3 6 7 10)
theorem t170583_ok : checkTreeNode 11 72 12 [2,1,0,9,7,5,8,11,4,6] [] [] t170583 = true := by
  decide +kernel
def t170582 : CertTree := (.conflictDup 2 4 4 7)
theorem t170582_ok : checkTreeNode 11 72 12 [2,1,11,9,7,5,8,0,4,6] [] [] t170582 = true := by
  decide +kernel
def t170581 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170581_ok : checkTreeNode 11 72 12 [2,1,0,9,7,5,8,0,4,6] [11] [] t170581 = true := by
  decide +kernel
def t170580 : CertTree := (.conflictDup 3 6 6 8)
theorem t170580_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,11,9,4,6] [] [] t170580 = true := by
  decide +kernel
def t170579 : CertTree := (.conflictDup 2 4 7 10)
theorem t170579_ok : checkTreeNode 11 72 12 [2,1,11,8,7,5,0,9,4,6] [] [] t170579 = true := by
  decide +kernel
def t170578 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170578_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,0,9,4,6] [11] [] t170578 = true := by
  decide +kernel
def t170577 : CertTree := (.conflictDup 4 7 7 10)
theorem t170577_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,9,11,4,6] [] [] t170577 = true := by
  decide +kernel
def t170576 : CertTree := (.conflictDup 0 3 5 7)
theorem t170576_ok : checkTreeNode 11 72 12 [2,1,11,8,7,5,9,0,4,6] [] [] t170576 = true := by
  decide +kernel
def t170575 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170575_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,9,0,4,6] [11] [] t170575 = true := by
  decide +kernel
def t170574 : CertTree := (.conflictDup 3 5 7 10)
theorem t170574_ok : checkTreeNode 11 72 12 [2,1,0,7,11,5,9,8,4,6] [] [] t170574 = true := by
  decide +kernel
def t170573 : CertTree := (.conflictDup 2 4 7 10)
theorem t170573_ok : checkTreeNode 11 72 12 [2,1,11,7,0,5,9,8,4,6] [] [] t170573 = true := by
  decide +kernel
def t170572 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170572_ok : checkTreeNode 11 72 12 [2,1,0,7,0,5,9,8,4,6] [11] [] t170572 = true := by
  decide +kernel
def t170571 : CertTree := (.conflictDup 3 5 5 7)
theorem t170571_ok : checkTreeNode 11 72 12 [2,1,0,7,9,5,11,8,4,6] [] [] t170571 = true := by
  decide +kernel
def t170570 : CertTree := (.conflictDup 2 4 7 10)
theorem t170570_ok : checkTreeNode 11 72 12 [2,1,11,7,9,5,0,8,4,6] [] [] t170570 = true := by
  decide +kernel
def t170569 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t170569_ok : checkTreeNode 11 72 12 [2,1,0,7,9,5,0,8,4,6] [11] [] t170569 = true := by
  decide +kernel
def t170568 : CertTree := (.conflictDup 3 6 7 10)
theorem t170568_ok : checkTreeNode 11 72 12 [2,1,0,7,9,5,8,11,4,6] [] [] t170568 = true := by
  decide +kernel
def t170567 : CertTree := (.conflictDup 0 3 4 6)
theorem t170567_ok : checkTreeNode 11 72 12 [2,1,11,7,9,5,8,0,4,6] [] [] t170567 = true := by
  decide +kernel
def t170566 : CertTree := (.dual 9999 [(833,p 0x54a41c4a0c24418820c2),(1667,p 0x4a101c318818c2)] [])
theorem t170566_ok : checkTreeNode 11 72 12 [2,1,0,7,9,5,8,0,4,6] [11] [] t170566 = true := by
  decide +kernel
def t170565 : CertTree := (.conflictDup 3 5 7 9)
theorem t170565_ok : checkTreeNode 11 72 12 [2,1,0,7,8,5,9,11,4,6] [] [] t170565 = true := by
  decide +kernel
def t170564 : CertTree := (.conflictDup 0 3 5 7)
theorem t170564_ok : checkTreeNode 11 72 12 [2,1,11,7,8,5,9,0,4,6] [] [] t170564 = true := by
  decide +kernel
def t170563 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170563_ok : checkTreeNode 11 72 12 [2,1,0,7,8,5,9,0,4,6] [11] [] t170563 = true := by
  decide +kernel
def t170562 : CertTree := (.branch false t198253 [(2,t198254),(4,t198255)])
theorem t170562_ok : checkTreeNode 11 72 12 [2,1,0,8,0,5,9,6,4,7] [] [] t170562 = true := by
  dsimp only [t170562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198253_ok,t198254_ok,t198255_ok]
  decide +kernel
def t170561 : CertTree := (.advance 4 6 t198252)
theorem t170561_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,11,6,4,9] [] [] t170561 = true := by
  dsimp only [t170561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198252_ok]
  decide +kernel
def t170560 : CertTree := (.conflictDup 2 4 7 10)
theorem t170560_ok : checkTreeNode 11 72 12 [2,1,11,8,7,5,0,6,4,9] [] [] t170560 = true := by
  decide +kernel
def t170559 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170559_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,0,6,4,9] [11] [] t170559 = true := by
  decide +kernel
def t170558 : CertTree := (.conflictDup 3 6 6 9)
theorem t170558_ok : checkTreeNode 11 72 12 [2,1,0,7,9,5,11,6,4,8] [] [] t170558 = true := by
  decide +kernel
def t170557 : CertTree := (.conflictDup 1 3 8 10)
theorem t170557_ok : checkTreeNode 11 72 12 [2,1,11,7,9,5,0,6,4,8] [] [] t170557 = true := by
  decide +kernel
def t170556 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170556_ok : checkTreeNode 11 72 12 [2,1,0,7,9,5,0,6,4,8] [11] [] t170556 = true := by
  decide +kernel
def t134565 : CertTree := (.advance 7 9 t170595)
theorem t134565_ok : checkTreeNode 11 72 11 [2,1,0,9,0,5,8,7,4,6] [] [] t134565 = true := by
  dsimp only [t134565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170595_ok]
  decide +kernel
def t134564 : CertTree := (.advance 7 9 t170594)
theorem t134564_ok : checkTreeNode 11 72 11 [2,1,0,0,8,5,9,7,4,6] [] [] t134564 = true := by
  dsimp only [t134564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170594_ok]
  decide +kernel
def t134563 : CertTree := (.advance 7 9 t170593)
theorem t134563_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,9,7,4,6] [] [] t134563 = true := by
  dsimp only [t134563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170593_ok]
  decide +kernel
def t134562 : CertTree := (.branch false t170590 [(2,t170591),(7,t170592)])
theorem t134562_ok : checkTreeNode 11 72 11 [2,1,0,9,8,5,7,0,4,6] [] [] t134562 = true := by
  dsimp only [t134562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170590_ok,t170591_ok,t170592_ok]
  decide +kernel
def t134561 : CertTree := (.branch false t170587 [(2,t170588),(4,t170589)])
theorem t134561_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,7,9,4,6] [] [] t134561 = true := by
  dsimp only [t134561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170587_ok,t170588_ok,t170589_ok]
  decide +kernel
def t134560 : CertTree := (.branch false t170584 [(2,t170585),(7,t170586)])
theorem t134560_ok : checkTreeNode 11 72 11 [2,1,0,8,9,5,7,0,4,6] [] [] t134560 = true := by
  dsimp only [t134560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170584_ok,t170585_ok,t170586_ok]
  decide +kernel
def t134559 : CertTree := (.branch false t170581 [(2,t170582),(7,t170583)])
theorem t134559_ok : checkTreeNode 11 72 11 [2,1,0,9,7,5,8,0,4,6] [] [] t134559 = true := by
  dsimp only [t134559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170581_ok,t170582_ok,t170583_ok]
  decide +kernel
def t134558 : CertTree := (.branch false t170578 [(2,t170579),(6,t170580)])
theorem t134558_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,0,9,4,6] [] [] t134558 = true := by
  dsimp only [t134558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170578_ok,t170579_ok,t170580_ok]
  decide +kernel
def t134557 : CertTree := (.branch false t170575 [(2,t170576),(7,t170577)])
theorem t134557_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,9,0,4,6] [] [] t134557 = true := by
  dsimp only [t134557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170575_ok,t170576_ok,t170577_ok]
  decide +kernel
def t134556 : CertTree := (.branch false t170572 [(2,t170573),(4,t170574)])
theorem t134556_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,9,8,4,6] [] [] t134556 = true := by
  dsimp only [t134556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170572_ok,t170573_ok,t170574_ok]
  decide +kernel
def t134555 : CertTree := (.branch false t170569 [(2,t170570),(6,t170571)])
theorem t134555_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,0,8,4,6] [] [] t134555 = true := by
  dsimp only [t134555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170569_ok,t170570_ok,t170571_ok]
  decide +kernel
def t134554 : CertTree := (.branch false t170566 [(2,t170567),(7,t170568)])
theorem t134554_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,8,0,4,6] [] [] t134554 = true := by
  dsimp only [t134554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170566_ok,t170567_ok,t170568_ok]
  decide +kernel
def t134553 : CertTree := (.branch false t170563 [(2,t170564),(7,t170565)])
theorem t134553_ok : checkTreeNode 11 72 11 [2,1,0,7,8,5,9,0,4,6] [] [] t134553 = true := by
  dsimp only [t134553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170563_ok,t170564_ok,t170565_ok]
  decide +kernel
def t134552 : CertTree := (.advance 8 10 t170562)
theorem t134552_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,9,6,4,7] [] [] t134552 = true := by
  dsimp only [t134552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170562_ok]
  decide +kernel
def t134551 : CertTree := (.branch false t170559 [(2,t170560),(6,t170561)])
theorem t134551_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,0,6,4,9] [] [] t134551 = true := by
  dsimp only [t134551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170559_ok,t170560_ok,t170561_ok]
  decide +kernel
def t134550 : CertTree := (.branch false t170556 [(2,t170557),(6,t170558)])
theorem t134550_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,0,6,4,8] [] [] t134550 = true := by
  dsimp only [t134550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170556_ok,t170557_ok,t170558_ok]
  decide +kernel
def t134549 : CertTree := (.conflictDup 3 6 6 9)
theorem t134549_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,6,10,4,9] [] [] t134549 = true := by
  decide +kernel
def t134548 : CertTree := (.conflictDup 0 3 8 10)
theorem t134548_ok : checkTreeNode 11 72 11 [2,1,10,8,7,5,6,0,4,9] [] [] t134548 = true := by
  decide +kernel
def t134547 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134547_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,6,0,4,9] [10] [] t134547 = true := by
  decide +kernel
def t134546 : CertTree := (.conflictDup 4 6 7 9)
theorem t134546_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,6,10,4,8] [] [] t134546 = true := by
  decide +kernel
def t134545 : CertTree := (.conflictDup 1 3 5 7)
theorem t134545_ok : checkTreeNode 11 72 11 [2,1,10,7,9,5,6,0,4,8] [] [] t134545 = true := by
  decide +kernel
def t134544 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134544_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,6,0,4,8] [10] [] t134544 = true := by
  decide +kernel
def t134543 : CertTree := (.conflictDup 5 7 7 9)
theorem t134543_ok : checkTreeNode 11 72 11 [2,1,0,7,6,5,9,10,4,8] [] [] t134543 = true := by
  decide +kernel
def t134542 : CertTree := (.conflictDup 0 4 4 7)
theorem t134542_ok : checkTreeNode 11 72 11 [2,1,10,7,6,5,9,0,4,8] [] [] t134542 = true := by
  decide +kernel
def t134541 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134541_ok : checkTreeNode 11 72 11 [2,1,0,7,6,5,9,0,4,8] [10] [] t134541 = true := by
  decide +kernel
def t134540 : CertTree := (.conflictDup 3 6 6 9)
theorem t134540_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,9,8,4,7] [] [] t134540 = true := by
  decide +kernel
def t134539 : CertTree := (.conflictDup 1 3 8 10)
theorem t134539_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,9,8,4,7] [] [] t134539 = true := by
  decide +kernel
def t134538 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134538_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,9,8,4,7] [10] [] t134538 = true := by
  decide +kernel
def t134537 : CertTree := (.conflictDup 3 5 5 7)
theorem t134537_ok : checkTreeNode 11 72 11 [2,1,0,6,9,5,10,8,4,7] [] [] t134537 = true := by
  decide +kernel
def t134536 : CertTree := (.conflictDup 1 3 8 10)
theorem t134536_ok : checkTreeNode 11 72 11 [2,1,10,6,9,5,0,8,4,7] [] [] t134536 = true := by
  decide +kernel
def t134535 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134535_ok : checkTreeNode 11 72 11 [2,1,0,6,9,5,0,8,4,7] [10] [] t134535 = true := by
  decide +kernel
def t134534 : CertTree := (.conflictDup 4 6 7 9)
theorem t134534_ok : checkTreeNode 11 72 11 [2,1,0,6,9,5,8,10,4,7] [] [] t134534 = true := by
  decide +kernel
def t134533 : CertTree := (.conflictDup 1 3 8 10)
theorem t134533_ok : checkTreeNode 11 72 11 [2,1,10,6,9,5,8,0,4,7] [] [] t134533 = true := by
  decide +kernel
def t134532 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134532_ok : checkTreeNode 11 72 11 [2,1,0,6,9,5,8,0,4,7] [10] [] t134532 = true := by
  decide +kernel
def t134531 : CertTree := (.conflictDup 3 5 6 8)
theorem t134531_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,9,7,4,8] [] [] t134531 = true := by
  decide +kernel
def t134530 : CertTree := (.conflictDup 0 4 7 10)
theorem t134530_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,9,7,4,8] [] [] t134530 = true := by
  decide +kernel
def t134529 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134529_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,9,7,4,8] [10] [] t134529 = true := by
  decide +kernel
def t134528 : CertTree := (.conflictDup 3 5 5 7)
theorem t134528_ok : checkTreeNode 11 72 11 [2,1,0,6,9,5,10,7,4,8] [] [] t134528 = true := by
  decide +kernel
def t134527 : CertTree := (.conflictDup 0 4 7 10)
theorem t134527_ok : checkTreeNode 11 72 11 [2,1,10,6,9,5,0,7,4,8] [] [] t134527 = true := by
  decide +kernel
def t134526 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134526_ok : checkTreeNode 11 72 11 [2,1,0,6,9,5,0,7,4,8] [10] [] t134526 = true := by
  decide +kernel
def t95653 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95653_ok : checkTreeNode 11 72 10 [2,1,0,0,9,5,8,7,4,6] [] [] t95653 = true := by
  decide +kernel
def t95652 : CertTree := (.advance 8 10 t134565)
theorem t95652_ok : checkTreeNode 11 72 10 [2,1,0,9,0,5,8,7,4,6] [] [] t95652 = true := by
  dsimp only [t95652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134565_ok]
  decide +kernel
def t95651 : CertTree := (.conflictDup 1 3 8 10)
theorem t95651_ok : checkTreeNode 11 72 10 [2,1,9,0,0,5,8,7,4,6] [] [] t95651 = true := by
  decide +kernel
def t95650 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t95650_ok : checkTreeNode 11 72 10 [2,1,0,0,0,5,8,7,4,6] [9] [] t95650 = true := by
  decide +kernel
def t95649 : CertTree := (.advance 8 10 t134564)
theorem t95649_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,9,7,4,6] [] [] t95649 = true := by
  dsimp only [t95649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134564_ok]
  decide +kernel
def t95648 : CertTree := (.conflictDup 3 5 7 10)
theorem t95648_ok : checkTreeNode 11 72 10 [2,1,0,9,8,5,0,7,4,6] [] [] t95648 = true := by
  decide +kernel
def t95647 : CertTree := (.conflictDup 1 3 8 10)
theorem t95647_ok : checkTreeNode 11 72 10 [2,1,9,0,8,5,0,7,4,6] [] [] t95647 = true := by
  decide +kernel
def t95646 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95646_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,0,7,4,6] [9] [] t95646 = true := by
  decide +kernel
def t95645 : CertTree := (.advance 8 10 t134563)
theorem t95645_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,9,7,4,6] [] [] t95645 = true := by
  dsimp only [t95645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134563_ok]
  decide +kernel
def t95644 : CertTree := (.conflictDup 3 5 7 10)
theorem t95644_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,0,7,4,6] [] [] t95644 = true := by
  decide +kernel
def t95643 : CertTree := (.conflictDup 1 3 8 10)
theorem t95643_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,0,7,4,6] [] [] t95643 = true := by
  decide +kernel
def t95642 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95642_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,0,7,4,6] [9] [] t95642 = true := by
  decide +kernel
def t95641 : CertTree := (.conflictDup 4 6 7 9)
theorem t95641_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,7,9,4,6] [] [] t95641 = true := by
  decide +kernel
def t95640 : CertTree := (.advance 8 10 t134562)
theorem t95640_ok : checkTreeNode 11 72 10 [2,1,0,9,8,5,7,0,4,6] [] [] t95640 = true := by
  dsimp only [t95640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134562_ok]
  decide +kernel
def t95639 : CertTree := (.conflictDup 1 3 8 10)
theorem t95639_ok : checkTreeNode 11 72 10 [2,1,9,0,8,5,7,0,4,6] [] [] t95639 = true := by
  decide +kernel
def t95638 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95638_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,7,0,4,6] [9] [] t95638 = true := by
  decide +kernel
def t95637 : CertTree := (.advance 8 10 t134561)
theorem t95637_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,7,9,4,6] [] [] t95637 = true := by
  dsimp only [t95637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134561_ok]
  decide +kernel
def t95636 : CertTree := (.advance 8 10 t134560)
theorem t95636_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,7,0,4,6] [] [] t95636 = true := by
  dsimp only [t95636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134560_ok]
  decide +kernel
def t95635 : CertTree := (.conflictDup 1 3 8 10)
theorem t95635_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,7,0,4,6] [] [] t95635 = true := by
  decide +kernel
def t95634 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95634_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,7,0,4,6] [9] [] t95634 = true := by
  decide +kernel
def t95633 : CertTree := (.conflictDup 5 7 7 9)
theorem t95633_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,8,9,4,6] [] [] t95633 = true := by
  decide +kernel
def t95632 : CertTree := (.advance 8 10 t134559)
theorem t95632_ok : checkTreeNode 11 72 10 [2,1,0,9,7,5,8,0,4,6] [] [] t95632 = true := by
  dsimp only [t95632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134559_ok]
  decide +kernel
def t95631 : CertTree := (.conflictDup 1 3 8 10)
theorem t95631_ok : checkTreeNode 11 72 10 [2,1,9,0,7,5,8,0,4,6] [] [] t95631 = true := by
  decide +kernel
def t95630 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95630_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,8,0,4,6] [9] [] t95630 = true := by
  decide +kernel
def t95629 : CertTree := (.advance 8 10 t134558)
theorem t95629_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,9,4,6] [] [] t95629 = true := by
  dsimp only [t95629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134558_ok]
  decide +kernel
def t95628 : CertTree := (.advance 8 10 t134557)
theorem t95628_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,9,0,4,6] [] [] t95628 = true := by
  dsimp only [t95628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134557_ok]
  decide +kernel
def t95627 : CertTree := (.conflictDup 1 3 8 10)
theorem t95627_ok : checkTreeNode 11 72 10 [2,1,9,8,7,5,0,0,4,6] [] [] t95627 = true := by
  decide +kernel
def t95626 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95626_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,0,4,6] [9] [] t95626 = true := by
  decide +kernel
def t95625 : CertTree := (.advance 8 10 t134556)
theorem t95625_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,9,8,4,6] [] [] t95625 = true := by
  dsimp only [t95625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134556_ok]
  decide +kernel
def t95624 : CertTree := (.advance 8 10 t134555)
theorem t95624_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,0,8,4,6] [] [] t95624 = true := by
  dsimp only [t95624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134555_ok]
  decide +kernel
def t95623 : CertTree := (.conflictDup 1 3 8 10)
theorem t95623_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,0,8,4,6] [] [] t95623 = true := by
  decide +kernel
def t95622 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95622_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,0,8,4,6] [9] [] t95622 = true := by
  decide +kernel
def t95621 : CertTree := (.conflictDup 5 7 7 9)
theorem t95621_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,8,9,4,6] [] [] t95621 = true := by
  decide +kernel
def t95620 : CertTree := (.advance 8 10 t134554)
theorem t95620_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,8,0,4,6] [] [] t95620 = true := by
  dsimp only [t95620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134554_ok]
  decide +kernel
def t95619 : CertTree := (.conflictDup 1 3 8 10)
theorem t95619_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,8,0,4,6] [] [] t95619 = true := by
  decide +kernel
def t95618 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95618_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,8,0,4,6] [9] [] t95618 = true := by
  decide +kernel
def t95617 : CertTree := (.conflictDup 4 6 7 9)
theorem t95617_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,9,4,6] [] [] t95617 = true := by
  decide +kernel
def t95616 : CertTree := (.advance 8 10 t134553)
theorem t95616_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,9,0,4,6] [] [] t95616 = true := by
  dsimp only [t95616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134553_ok]
  decide +kernel
def t95615 : CertTree := (.conflictDup 1 3 8 10)
theorem t95615_ok : checkTreeNode 11 72 10 [2,1,9,7,8,5,0,0,4,6] [] [] t95615 = true := by
  decide +kernel
def t95614 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95614_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,0,4,6] [9] [] t95614 = true := by
  decide +kernel
def t95613 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95613_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,9,6,4,7] [] [] t95613 = true := by
  decide +kernel
def t95612 : CertTree := (.conflictDup 3 5 7 10)
theorem t95612_ok : checkTreeNode 11 72 10 [2,1,0,9,8,5,0,6,4,7] [] [] t95612 = true := by
  decide +kernel
def t95611 : CertTree := (.conflictDup 1 3 7 9)
theorem t95611_ok : checkTreeNode 11 72 10 [2,1,9,0,8,5,0,6,4,7] [] [] t95611 = true := by
  decide +kernel
def t95610 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95610_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,0,6,4,7] [9] [] t95610 = true := by
  decide +kernel
def t95609 : CertTree := (.advance 7 9 t134552)
theorem t95609_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,9,6,4,7] [] [] t95609 = true := by
  dsimp only [t95609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134552_ok]
  decide +kernel
def t95608 : CertTree := (.conflictDup 3 5 7 10)
theorem t95608_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,0,6,4,7] [] [] t95608 = true := by
  decide +kernel
def t95607 : CertTree := (.conflictDup 2 4 7 10)
theorem t95607_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,0,6,4,7] [] [] t95607 = true := by
  decide +kernel
def t95606 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95606_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,0,6,4,7] [9] [] t95606 = true := by
  decide +kernel
def t95605 : CertTree := (.advance 7 9 t134551)
theorem t95605_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,6,4,9] [] [] t95605 = true := by
  dsimp only [t95605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134551_ok]
  decide +kernel
def t95604 : CertTree := (.conflictDup 3 5 6 8)
theorem t95604_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,9,6,4,0] [] [] t95604 = true := by
  decide +kernel
def t95603 : CertTree := (.conflictDup 1 3 7 9)
theorem t95603_ok : checkTreeNode 11 72 10 [2,1,9,8,7,5,0,6,4,0] [] [] t95603 = true := by
  decide +kernel
def t95602 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95602_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,6,4,0] [9] [] t95602 = true := by
  decide +kernel
def t95601 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t95601_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,9,6,4,8] [] [] t95601 = true := by
  decide +kernel
def t95600 : CertTree := (.advance 7 9 t134550)
theorem t95600_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,0,6,4,8] [] [] t95600 = true := by
  dsimp only [t95600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134550_ok]
  decide +kernel
def t95599 : CertTree := (.conflictDup 0 3 8 10)
theorem t95599_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,0,6,4,8] [] [] t95599 = true := by
  decide +kernel
def t95598 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95598_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,0,6,4,8] [9] [] t95598 = true := by
  decide +kernel
def t95597 : CertTree := (.conflictDup 4 6 8 10)
theorem t95597_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,6,4,9] [] [] t95597 = true := by
  decide +kernel
def t95596 : CertTree := (.conflictDup 3 5 6 8)
theorem t95596_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,9,6,4,0] [] [] t95596 = true := by
  decide +kernel
def t95595 : CertTree := (.conflictDup 1 3 7 9)
theorem t95595_ok : checkTreeNode 11 72 10 [2,1,9,7,8,5,0,6,4,0] [] [] t95595 = true := by
  decide +kernel
def t95594 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95594_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,6,4,0] [9] [] t95594 = true := by
  decide +kernel
def t95593 : CertTree := (.branch false t134547 [(2,t134548),(7,t134549)])
theorem t95593_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,6,0,4,9] [] [] t95593 = true := by
  dsimp only [t95593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134547_ok,t134548_ok,t134549_ok]
  decide +kernel
def t95592 : CertTree := (.conflictDup 3 5 6 8)
theorem t95592_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,6,9,4,0] [] [] t95592 = true := by
  decide +kernel
def t95591 : CertTree := (.conflictDup 1 4 4 7)
theorem t95591_ok : checkTreeNode 11 72 10 [2,1,9,8,7,5,6,0,4,0] [] [] t95591 = true := by
  decide +kernel
def t95590 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95590_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,6,0,4,0] [9] [] t95590 = true := by
  decide +kernel
def t95589 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t95589_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,6,9,4,8] [] [] t95589 = true := by
  decide +kernel
def t95588 : CertTree := (.branch false t134544 [(2,t134545),(7,t134546)])
theorem t95588_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,6,0,4,8] [] [] t95588 = true := by
  dsimp only [t95588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134544_ok,t134545_ok,t134546_ok]
  decide +kernel
def t95587 : CertTree := (.conflictDup 0 3 8 10)
theorem t95587_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,6,0,4,8] [] [] t95587 = true := by
  decide +kernel
def t95586 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95586_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,6,0,4,8] [9] [] t95586 = true := by
  decide +kernel
def t95585 : CertTree := (.conflictDup 4 6 8 10)
theorem t95585_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,6,0,4,9] [] [] t95585 = true := by
  decide +kernel
def t95584 : CertTree := (.conflictDup 4 6 7 9)
theorem t95584_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,6,9,4,0] [] [] t95584 = true := by
  decide +kernel
def t95583 : CertTree := (.conflictDup 0 4 4 7)
theorem t95583_ok : checkTreeNode 11 72 10 [2,1,9,7,8,5,6,0,4,0] [] [] t95583 = true := by
  decide +kernel
def t95582 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95582_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,6,0,4,0] [9] [] t95582 = true := by
  decide +kernel
def t95581 : CertTree := (.conflictDup 3 5 7 9)
theorem t95581_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,0,9,4,8] [] [] t95581 = true := by
  decide +kernel
def t95580 : CertTree := (.branch false t134541 [(2,t134542),(7,t134543)])
theorem t95580_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,9,0,4,8] [] [] t95580 = true := by
  dsimp only [t95580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134541_ok,t134542_ok,t134543_ok]
  decide +kernel
def t95579 : CertTree := (.conflictDup 0 3 8 10)
theorem t95579_ok : checkTreeNode 11 72 10 [2,1,9,7,6,5,0,0,4,8] [] [] t95579 = true := by
  decide +kernel
def t95578 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95578_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,0,0,4,8] [9] [] t95578 = true := by
  decide +kernel
def t95577 : CertTree := (.conflictDup 3 5 8 10)
theorem t95577_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,0,8,4,9] [] [] t95577 = true := by
  decide +kernel
def t95576 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95576_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,9,8,4,0] [] [] t95576 = true := by
  decide +kernel
def t95575 : CertTree := (.conflictDup 0 3 7 9)
theorem t95575_ok : checkTreeNode 11 72 10 [2,1,9,7,6,5,0,8,4,0] [] [] t95575 = true := by
  decide +kernel
def t95574 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95574_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,0,8,4,0] [9] [] t95574 = true := by
  decide +kernel
def t95573 : CertTree := (.branch false t134538 [(2,t134539),(4,t134540)])
theorem t95573_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,9,8,4,7] [] [] t95573 = true := by
  dsimp only [t95573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134538_ok,t134539_ok,t134540_ok]
  decide +kernel
def t95572 : CertTree := (.branch false t134535 [(2,t134536),(6,t134537)])
theorem t95572_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,0,8,4,7] [] [] t95572 = true := by
  dsimp only [t95572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134535_ok,t134536_ok,t134537_ok]
  decide +kernel
def t95571 : CertTree := (.conflictDup 0 3 7 9)
theorem t95571_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,0,8,4,7] [] [] t95571 = true := by
  decide +kernel
def t95570 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95570_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,0,8,4,7] [9] [] t95570 = true := by
  decide +kernel
def t95569 : CertTree := (.conflictDup 5 7 7 9)
theorem t95569_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,8,9,4,7] [] [] t95569 = true := by
  decide +kernel
def t95568 : CertTree := (.branch false t134532 [(2,t134533),(7,t134534)])
theorem t95568_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,8,0,4,7] [] [] t95568 = true := by
  dsimp only [t95568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134532_ok,t134533_ok,t134534_ok]
  decide +kernel
def t95567 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t95567_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,8,0,4,7] [] [] t95567 = true := by
  decide +kernel
def t95566 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95566_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,8,0,4,7] [9] [] t95566 = true := by
  decide +kernel
def t95565 : CertTree := (.conflictDup 4 6 7 9)
theorem t95565_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,9,4,7] [] [] t95565 = true := by
  decide +kernel
def t95564 : CertTree := (.conflictDup 3 5 5 7)
theorem t95564_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,9,0,4,7] [] [] t95564 = true := by
  decide +kernel
def t95563 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t95563_ok : checkTreeNode 11 72 10 [2,1,9,6,8,5,0,0,4,7] [] [] t95563 = true := by
  decide +kernel
def t95562 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95562_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,0,4,7] [9] [] t95562 = true := by
  decide +kernel
def t95561 : CertTree := (.branch false t134529 [(2,t134530),(4,t134531)])
theorem t95561_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,9,7,4,8] [] [] t95561 = true := by
  dsimp only [t95561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134529_ok,t134530_ok,t134531_ok]
  decide +kernel
def t95560 : CertTree := (.branch false t134526 [(2,t134527),(6,t134528)])
theorem t95560_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,0,7,4,8] [] [] t95560 = true := by
  dsimp only [t95560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134526_ok,t134527_ok,t134528_ok]
  decide +kernel
def t95559 : CertTree := (.conflictDup 0 3 8 10)
theorem t95559_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,0,7,4,8] [] [] t95559 = true := by
  decide +kernel
def t95558 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95558_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,0,7,4,8] [9] [] t95558 = true := by
  decide +kernel
def t95557 : CertTree := (.conflictDup 4 6 8 10)
theorem t95557_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,7,4,9] [] [] t95557 = true := by
  decide +kernel
def t95556 : CertTree := (.conflictDup 3 5 5 7)
theorem t95556_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,9,7,4,0] [] [] t95556 = true := by
  decide +kernel
def t95555 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95555_ok : checkTreeNode 11 72 10 [2,1,9,6,8,5,0,7,4,0] [] [] t95555 = true := by
  decide +kernel
def t95554 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95554_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,7,4,0] [9] [] t95554 = true := by
  decide +kernel
def t95553 : CertTree := (.conflictDup 4 6 8 10)
theorem t95553_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,7,0,4,9] [] [] t95553 = true := by
  decide +kernel
def t95552 : CertTree := (.conflictDup 4 6 7 9)
theorem t95552_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,7,9,4,0] [] [] t95552 = true := by
  decide +kernel
def t95551 : CertTree := (.conflictDup 0 3 5 7)
theorem t95551_ok : checkTreeNode 11 72 10 [2,1,9,6,8,5,7,0,4,0] [] [] t95551 = true := by
  decide +kernel
def t95550 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95550_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,7,0,4,0] [9] [] t95550 = true := by
  decide +kernel
def t58340 : CertTree := (.branch false t95650 [(2,t95651),(3,t95652),(4,t95653)])
theorem t58340_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,8,7,4,6] [] [] t58340 = true := by
  dsimp only [t58340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95650_ok,t95651_ok,t95652_ok,t95653_ok]
  decide +kernel
def t58339 : CertTree := (.branch false t95646 [(2,t95647),(3,t95648),(6,t95649)])
theorem t58339_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,0,7,4,6] [] [] t58339 = true := by
  dsimp only [t58339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95646_ok,t95647_ok,t95648_ok,t95649_ok]
  decide +kernel
def t58338 : CertTree := (.branch false t95642 [(2,t95643),(4,t95644),(6,t95645)])
theorem t58338_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,0,7,4,6] [] [] t58338 = true := by
  dsimp only [t58338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95642_ok,t95643_ok,t95644_ok,t95645_ok]
  decide +kernel
def t58337 : CertTree := (.conflictDup 0 3 7 9)
theorem t58337_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,0,7,4,6] [] [] t58337 = true := by
  decide +kernel
def t58336 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58336_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,0,7,4,6] [8] [] t58336 = true := by
  decide +kernel
def t58335 : CertTree := (.conflictDup 5 7 7 9)
theorem t58335_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,7,8,4,6] [] [] t58335 = true := by
  decide +kernel
def t58334 : CertTree := (.branch false t95638 [(2,t95639),(3,t95640),(7,t95641)])
theorem t58334_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,7,0,4,6] [] [] t58334 = true := by
  dsimp only [t58334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95638_ok,t95639_ok,t95640_ok,t95641_ok]
  decide +kernel
def t58333 : CertTree := (.branch false t95634 [(2,t95635),(4,t95636),(7,t95637)])
theorem t58333_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,7,0,4,6] [] [] t58333 = true := by
  dsimp only [t58333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95634_ok,t95635_ok,t95636_ok,t95637_ok]
  decide +kernel
def t58332 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t58332_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,7,0,4,6] [] [] t58332 = true := by
  decide +kernel
def t58331 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t58331_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,7,0,4,6] [8] [] t58331 = true := by
  decide +kernel
def t58330 : CertTree := (.conflictDup 4 6 7 9)
theorem t58330_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,8,4,6] [] [] t58330 = true := by
  decide +kernel
def t58329 : CertTree := (.branch false t95630 [(2,t95631),(3,t95632),(7,t95633)])
theorem t58329_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,8,0,4,6] [] [] t58329 = true := by
  dsimp only [t58329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95630_ok,t95631_ok,t95632_ok,t95633_ok]
  decide +kernel
def t58328 : CertTree := (.branch false t95626 [(2,t95627),(6,t95628),(7,t95629)])
theorem t58328_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,0,0,4,6] [] [] t58328 = true := by
  dsimp only [t58328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95626_ok,t95627_ok,t95628_ok,t95629_ok]
  decide +kernel
def t58327 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t58327_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,0,0,4,6] [] [] t58327 = true := by
  decide +kernel
def t58326 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t58326_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,0,4,6] [8] [] t58326 = true := by
  decide +kernel
def t58325 : CertTree := (.branch false t95622 [(2,t95623),(4,t95624),(6,t95625)])
theorem t58325_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,8,4,6] [] [] t58325 = true := by
  dsimp only [t58325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95622_ok,t95623_ok,t95624_ok,t95625_ok]
  decide +kernel
def t58324 : CertTree := (.branch false t95618 [(2,t95619),(4,t95620),(7,t95621)])
theorem t58324_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,8,0,4,6] [] [] t58324 = true := by
  dsimp only [t58324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95618_ok,t95619_ok,t95620_ok,t95621_ok]
  decide +kernel
def t58323 : CertTree := (.branch false t95614 [(2,t95615),(6,t95616),(7,t95617)])
theorem t58323_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,0,0,4,6] [] [] t58323 = true := by
  dsimp only [t58323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95614_ok,t95615_ok,t95616_ok,t95617_ok]
  decide +kernel
def t58322 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t58322_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,0,0,4,6] [] [] t58322 = true := by
  decide +kernel
def t58321 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t58321_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,0,4,6] [8] [] t58321 = true := by
  decide +kernel
def t58320 : CertTree := (.dual 10000 [(1667,p 0x34b1c318818c2),(1666,p 0x3491c318818c2),(1667,p 0x162108)] [])
theorem t58320_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,8,6,4,7] [] [] t58320 = true := by
  decide +kernel
def t58319 : CertTree := (.branch false t95610 [(2,t95611),(3,t95612),(6,t95613)])
theorem t58319_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,0,6,4,7] [] [] t58319 = true := by
  dsimp only [t58319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95610_ok,t95611_ok,t95612_ok,t95613_ok]
  decide +kernel
def t58318 : CertTree := (.branch false t95606 [(2,t95607),(4,t95608),(6,t95609)])
theorem t58318_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,0,6,4,7] [] [] t58318 = true := by
  dsimp only [t58318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95606_ok,t95607_ok,t95608_ok,t95609_ok]
  decide +kernel
def t58317 : CertTree := (.conflictDup 0 3 8 10)
theorem t58317_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,0,6,4,7] [] [] t58317 = true := by
  decide +kernel
def t58316 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58316_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,0,6,4,7] [8] [] t58316 = true := by
  decide +kernel
def t58315 : CertTree := (.conflictDup 4 6 8 10)
theorem t58315_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,6,4,8] [] [] t58315 = true := by
  decide +kernel
def t58314 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58314_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,8,6,4,0] [] [] t58314 = true := by
  decide +kernel
def t58313 : CertTree := (.branch false t95602 [(2,t95603),(6,t95604),(9,t95605)])
theorem t58313_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,0,6,4,0] [] [] t58313 = true := by
  dsimp only [t58313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95602_ok,t95603_ok,t95604_ok,t95605_ok]
  decide +kernel
def t58312 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t58312_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,0,6,4,0] [] [] t58312 = true := by
  decide +kernel
def t58311 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t58311_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,6,4,0] [8] [] t58311 = true := by
  decide +kernel
def t58310 : CertTree := (.branch false t95598 [(2,t95599),(4,t95600),(6,t95601)])
theorem t58310_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,6,4,8] [] [] t58310 = true := by
  dsimp only [t58310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95598_ok,t95599_ok,t95600_ok,t95601_ok]
  decide +kernel
def t58309 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58309_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,8,6,4,0] [] [] t58309 = true := by
  decide +kernel
def t58308 : CertTree := (.branch false t95594 [(2,t95595),(6,t95596),(9,t95597)])
theorem t58308_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,0,6,4,0] [] [] t58308 = true := by
  dsimp only [t58308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95594_ok,t95595_ok,t95596_ok,t95597_ok]
  decide +kernel
def t58307 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t58307_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,0,6,4,0] [] [] t58307 = true := by
  decide +kernel
def t58306 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t58306_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,6,4,0] [8] [] t58306 = true := by
  decide +kernel
def t58305 : CertTree := (.conflictDup 4 6 8 10)
theorem t58305_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,6,0,4,8] [] [] t58305 = true := by
  decide +kernel
def t58304 : CertTree := (.conflictDup 4 6 7 9)
theorem t58304_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,6,8,4,0] [] [] t58304 = true := by
  decide +kernel
def t58303 : CertTree := (.branch false t95590 [(2,t95591),(7,t95592),(9,t95593)])
theorem t58303_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,6,0,4,0] [] [] t58303 = true := by
  dsimp only [t58303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95590_ok,t95591_ok,t95592_ok,t95593_ok]
  decide +kernel
def t58302 : CertTree := (.conflictDup 0 3 5 7)
theorem t58302_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,6,0,4,0] [] [] t58302 = true := by
  decide +kernel
def t58301 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58301_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,6,0,4,0] [8] [] t58301 = true := by
  decide +kernel
def t58300 : CertTree := (.branch false t95586 [(2,t95587),(4,t95588),(7,t95589)])
theorem t58300_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,6,0,4,8] [] [] t58300 = true := by
  dsimp only [t58300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95586_ok,t95587_ok,t95588_ok,t95589_ok]
  decide +kernel
def t58299 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58299_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,6,8,4,0] [] [] t58299 = true := by
  decide +kernel
def t58298 : CertTree := (.branch false t95582 [(2,t95583),(7,t95584),(9,t95585)])
theorem t58298_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,6,0,4,0] [] [] t58298 = true := by
  dsimp only [t58298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95582_ok,t95583_ok,t95584_ok,t95585_ok]
  decide +kernel
def t58297 : CertTree := (.conflictDup 0 3 5 7)
theorem t58297_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,6,0,4,0] [] [] t58297 = true := by
  decide +kernel
def t58296 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t58296_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,6,0,4,0] [8] [] t58296 = true := by
  decide +kernel
def t58295 : CertTree := (.conflictDup 5 7 8 10)
theorem t58295_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,7,0,4,8] [] [] t58295 = true := by
  decide +kernel
def t58294 : CertTree := (.conflictDup 5 7 7 9)
theorem t58294_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,7,8,4,0] [] [] t58294 = true := by
  decide +kernel
def t58293 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t58293_ok : checkTreeNode 11 72 9 [2,1,0,8,6,5,7,0,4,0] [] [] t58293 = true := by
  decide +kernel
def t58292 : CertTree := (.conflictDup 0 3 4 6)
theorem t58292_ok : checkTreeNode 11 72 9 [2,1,8,0,6,5,7,0,4,0] [] [] t58292 = true := by
  decide +kernel
def t58291 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58291_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,7,0,4,0] [8] [] t58291 = true := by
  decide +kernel
def t58290 : CertTree := (.branch false t95578 [(2,t95579),(6,t95580),(7,t95581)])
theorem t58290_ok : checkTreeNode 11 72 9 [2,1,0,7,6,5,0,0,4,8] [] [] t58290 = true := by
  dsimp only [t58290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95578_ok,t95579_ok,t95580_ok,t95581_ok]
  decide +kernel
def t58289 : CertTree := (.branch false t95574 [(2,t95575),(6,t95576),(9,t95577)])
theorem t58289_ok : checkTreeNode 11 72 9 [2,1,0,7,6,5,0,8,4,0] [] [] t58289 = true := by
  dsimp only [t58289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95574_ok,t95575_ok,t95576_ok,t95577_ok]
  decide +kernel
def t58288 : CertTree := (.conflictDup 3 5 5 7)
theorem t58288_ok : checkTreeNode 11 72 9 [2,1,0,7,6,5,8,0,4,0] [] [] t58288 = true := by
  decide +kernel
def t58287 : CertTree := (.conflictDup 0 3 4 6)
theorem t58287_ok : checkTreeNode 11 72 9 [2,1,8,7,6,5,0,0,4,0] [] [] t58287 = true := by
  decide +kernel
def t58286 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t58286_ok : checkTreeNode 11 72 9 [2,1,0,7,6,5,0,0,4,0] [8] [] t58286 = true := by
  decide +kernel
def t58285 : CertTree := (.branch false t95570 [(2,t95571),(4,t95572),(6,t95573)])
theorem t58285_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,8,4,7] [] [] t58285 = true := by
  dsimp only [t58285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95570_ok,t95571_ok,t95572_ok,t95573_ok]
  decide +kernel
def t58284 : CertTree := (.branch false t95566 [(2,t95567),(4,t95568),(7,t95569)])
theorem t58284_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,8,0,4,7] [] [] t58284 = true := by
  dsimp only [t58284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95566_ok,t95567_ok,t95568_ok,t95569_ok]
  decide +kernel
def t58283 : CertTree := (.branch false t95562 [(2,t95563),(6,t95564),(7,t95565)])
theorem t58283_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,0,0,4,7] [] [] t58283 = true := by
  dsimp only [t58283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95562_ok,t95563_ok,t95564_ok,t95565_ok]
  decide +kernel
def t58282 : CertTree := (.conflictDup 0 3 8 10)
theorem t58282_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,0,0,4,7] [] [] t58282 = true := by
  decide +kernel
def t58281 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t58281_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,0,4,7] [8] [] t58281 = true := by
  decide +kernel
def t58280 : CertTree := (.branch false t95558 [(2,t95559),(4,t95560),(6,t95561)])
theorem t58280_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,7,4,8] [] [] t58280 = true := by
  dsimp only [t58280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95558_ok,t95559_ok,t95560_ok,t95561_ok]
  decide +kernel
def t58279 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58279_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,8,7,4,0] [] [] t58279 = true := by
  decide +kernel
def t58278 : CertTree := (.branch false t95554 [(2,t95555),(6,t95556),(9,t95557)])
theorem t58278_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,0,7,4,0] [] [] t58278 = true := by
  dsimp only [t58278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95554_ok,t95555_ok,t95556_ok,t95557_ok]
  decide +kernel
def t58277 : CertTree := (.conflictDup 0 3 7 9)
theorem t58277_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,0,7,4,0] [] [] t58277 = true := by
  decide +kernel
def t58276 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t58276_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,7,4,0] [8] [] t58276 = true := by
  decide +kernel
def t58275 : CertTree := (.conflictDup 5 7 8 10)
theorem t58275_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,7,0,4,8] [] [] t58275 = true := by
  decide +kernel
def t58274 : CertTree := (.conflictDup 5 7 7 9)
theorem t58274_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,7,8,4,0] [] [] t58274 = true := by
  decide +kernel
def t58273 : CertTree := (.branch false t95550 [(2,t95551),(7,t95552),(9,t95553)])
theorem t58273_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,7,0,4,0] [] [] t58273 = true := by
  dsimp only [t58273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95550_ok,t95551_ok,t95552_ok,t95553_ok]
  decide +kernel
def t58272 : CertTree := (.dual 10000 [(385,p 0xa94a495290712830f1ca40e51852882942),(1153,p 0x2a529254941c420c3462902946),(5000,p 0x5294)] [])
theorem t58272_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,7,0,4,0] [] [] t58272 = true := by
  decide +kernel
def t58271 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t58271_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,7,0,4,0] [8] [] t58271 = true := by
  decide +kernel
def t58270 : CertTree := (.conflictDup 4 6 8 10)
theorem t58270_ok : checkTreeNode 11 72 9 [2,1,0,6,7,5,0,0,4,8] [] [] t58270 = true := by
  decide +kernel
def t58269 : CertTree := (.conflictDup 4 6 7 9)
theorem t58269_ok : checkTreeNode 11 72 9 [2,1,0,6,7,5,0,8,4,0] [] [] t58269 = true := by
  decide +kernel
def t58268 : CertTree := (.conflictDup 3 5 5 7)
theorem t58268_ok : checkTreeNode 11 72 9 [2,1,0,6,7,5,8,0,4,0] [] [] t58268 = true := by
  decide +kernel
def t58267 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c8),(2,p 0xa94a49554839839ca),(2,p 0x54a524a9e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t58267_ok : checkTreeNode 11 72 9 [2,1,8,6,7,5,0,0,4,0] [] [] t58267 = true := by
  decide +kernel
def t58266 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t58266_ok : checkTreeNode 11 72 9 [2,1,0,6,7,5,0,0,4,0] [8] [] t58266 = true := by
  decide +kernel
def t29831 : CertTree := (.branch false t58336 [(2,t58337),(3,t58338),(4,t58339),(6,t58340)])
theorem t29831_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,7,4,6] [] [] t29831 = true := by
  dsimp only [t29831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58336_ok,t58337_ok,t58338_ok,t58339_ok,t58340_ok]
  decide +kernel
def t29830 : CertTree := (.branch false t58331 [(2,t58332),(3,t58333),(4,t58334),(7,t58335)])
theorem t29830_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,7,0,4,6] [] [] t29830 = true := by
  dsimp only [t29830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58331_ok,t58332_ok,t58333_ok,t58334_ok,t58335_ok]
  decide +kernel
def t29829 : CertTree := (.branch false t58326 [(2,t58327),(3,t58328),(6,t58329),(7,t58330)])
theorem t29829_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,0,0,4,6] [] [] t29829 = true := by
  dsimp only [t29829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58326_ok,t58327_ok,t58328_ok,t58329_ok,t58330_ok]
  decide +kernel
def t29828 : CertTree := (.branch false t58321 [(2,t58322),(4,t58323),(6,t58324),(7,t58325)])
theorem t29828_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,0,0,4,6] [] [] t29828 = true := by
  dsimp only [t29828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58321_ok,t58322_ok,t58323_ok,t58324_ok,t58325_ok]
  decide +kernel
def t29827 : CertTree := (.conflictDup 0 3 8 10)
theorem t29827_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,0,0,4,6] [] [] t29827 = true := by
  decide +kernel
def t29826 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29826_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,0,4,6] [7] [] t29826 = true := by
  decide +kernel
def t29825 : CertTree := (.branch false t58316 [(2,t58317),(3,t58318),(4,t58319),(6,t58320)])
theorem t29825_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,6,4,7] [] [] t29825 = true := by
  dsimp only [t29825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58316_ok,t58317_ok,t58318_ok,t58319_ok,t58320_ok]
  decide +kernel
def t29824 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29824_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,7,6,4,0] [] [] t29824 = true := by
  decide +kernel
def t29823 : CertTree := (.branch false t58311 [(2,t58312),(3,t58313),(6,t58314),(9,t58315)])
theorem t29823_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,0,6,4,0] [] [] t29823 = true := by
  dsimp only [t29823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58311_ok,t58312_ok,t58313_ok,t58314_ok,t58315_ok]
  decide +kernel
def t29822 : CertTree := (.branch false t58306 [(2,t58307),(4,t58308),(6,t58309),(9,t58310)])
theorem t29822_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,0,6,4,0] [] [] t29822 = true := by
  dsimp only [t29822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58306_ok,t58307_ok,t58308_ok,t58309_ok,t58310_ok]
  decide +kernel
def t29821 : CertTree := (.conflictDup 0 3 7 9)
theorem t29821_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,0,6,4,0] [] [] t29821 = true := by
  decide +kernel
def t29820 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t29820_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,6,4,0] [7] [] t29820 = true := by
  decide +kernel
def t29819 : CertTree := (.conflictDup 5 7 8 10)
theorem t29819_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,6,0,4,7] [] [] t29819 = true := by
  decide +kernel
def t29818 : CertTree := (.conflictDup 5 7 7 9)
theorem t29818_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,6,7,4,0] [] [] t29818 = true := by
  decide +kernel
def t29817 : CertTree := (.branch false t58301 [(2,t58302),(3,t58303),(7,t58304),(9,t58305)])
theorem t29817_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,6,0,4,0] [] [] t29817 = true := by
  dsimp only [t29817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58301_ok,t58302_ok,t58303_ok,t58304_ok,t58305_ok]
  decide +kernel
def t29816 : CertTree := (.branch false t58296 [(2,t58297),(4,t58298),(7,t58299),(9,t58300)])
theorem t29816_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,6,0,4,0] [] [] t29816 = true := by
  dsimp only [t29816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58296_ok,t58297_ok,t58298_ok,t58299_ok,t58300_ok]
  decide +kernel
def t29815 : CertTree := (.dual 10002 [(455,p 0x1529492a520e25061e58841842082102),(909,p 0xa94a49325071e58841842082102),(1363,p 0x2a529225081a2108),(1818,p 0x152949162108)] [])
theorem t29815_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,6,0,4,0] [] [] t29815 = true := by
  decide +kernel
def t29814 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t29814_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,6,0,4,0] [7] [] t29814 = true := by
  decide +kernel
def t29813 : CertTree := (.conflictDup 4 6 8 10)
theorem t29813_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,0,4,7] [] [] t29813 = true := by
  decide +kernel
def t29812 : CertTree := (.conflictDup 4 6 7 9)
theorem t29812_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,7,4,0] [] [] t29812 = true := by
  decide +kernel
def t29811 : CertTree := (.branch false t58291 [(2,t58292),(3,t58293),(7,t58294),(9,t58295)])
theorem t29811_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,7,0,4,0] [] [] t29811 = true := by
  dsimp only [t29811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58291_ok,t58292_ok,t58293_ok,t58294_ok,t58295_ok]
  decide +kernel
def t29810 : CertTree := (.branch false t58286 [(2,t58287),(6,t58288),(7,t58289),(9,t58290)])
theorem t29810_ok : checkTreeNode 11 72 8 [2,1,0,7,6,5,0,0,4,0] [] [] t29810 = true := by
  dsimp only [t29810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58286_ok,t58287_ok,t58288_ok,t58289_ok,t58290_ok]
  decide +kernel
def t29809 : CertTree := (.dual 10002 [(244,p 0x1529492a992730739478c41862083102),(732,p 0x2a52924cf1ce61a2106),(2683,p 0xa94a4933c73982108),(731,p 0x2a52924c739c2108),(488,p 0xa94a48739c2108)] [])
theorem t29809_ok : checkTreeNode 11 72 8 [2,1,7,0,6,5,0,0,4,0] [] [] t29809 = true := by
  decide +kernel
def t29808 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t29808_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,0,4,0] [7] [] t29808 = true := by
  decide +kernel
def t29807 : CertTree := (.branch false t58281 [(2,t58282),(4,t58283),(6,t58284),(7,t58285)])
theorem t29807_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,0,4,7] [] [] t29807 = true := by
  dsimp only [t29807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58281_ok,t58282_ok,t58283_ok,t58284_ok,t58285_ok]
  decide +kernel
def t29806 : CertTree := (.branch false t58276 [(2,t58277),(4,t58278),(6,t58279),(9,t58280)])
theorem t29806_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,7,4,0] [] [] t29806 = true := by
  dsimp only [t29806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58276_ok,t58277_ok,t58278_ok,t58279_ok,t58280_ok]
  decide +kernel
def t29805 : CertTree := (.branch false t58271 [(2,t58272),(4,t58273),(7,t58274),(9,t58275)])
theorem t29805_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,7,0,4,0] [] [] t29805 = true := by
  dsimp only [t29805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58271_ok,t58272_ok,t58273_ok,t58274_ok,t58275_ok]
  decide +kernel
def t29804 : CertTree := (.branch false t58266 [(2,t58267),(6,t58268),(7,t58269),(9,t58270)])
theorem t29804_ok : checkTreeNode 11 72 8 [2,1,0,6,7,5,0,0,4,0] [] [] t29804 = true := by
  dsimp only [t29804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58266_ok,t58267_ok,t58268_ok,t58269_ok,t58270_ok]
  decide +kernel
def t29803 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t29803_ok : checkTreeNode 11 72 8 [2,1,7,6,0,5,0,0,4,0] [] [] t29803 = true := by
  decide +kernel
def t29802 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t29802_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,0,4,0] [7] [] t29802 = true := by
  decide +kernel
def t12318 : CertTree := (.branch false t29826 [(2,t29827),(3,t29828),(4,t29829),(6,t29830),(7,t29831)])
theorem t12318_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,0,4,6] [] [] t12318 = true := by
  dsimp only [t12318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29826_ok,t29827_ok,t29828_ok,t29829_ok,t29830_ok,t29831_ok]
  decide +kernel
def t12317 : CertTree := (.branch false t29820 [(2,t29821),(3,t29822),(4,t29823),(6,t29824),(9,t29825)])
theorem t12317_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,6,4,0] [] [] t12317 = true := by
  dsimp only [t12317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29820_ok,t29821_ok,t29822_ok,t29823_ok,t29824_ok,t29825_ok]
  decide +kernel
def t12316 : CertTree := (.branch false t29814 [(2,t29815),(3,t29816),(4,t29817),(7,t29818),(9,t29819)])
theorem t12316_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,6,0,4,0] [] [] t12316 = true := by
  dsimp only [t12316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29814_ok,t29815_ok,t29816_ok,t29817_ok,t29818_ok,t29819_ok]
  decide +kernel
def t12315 : CertTree := (.branch false t29808 [(2,t29809),(3,t29810),(6,t29811),(7,t29812),(9,t29813)])
theorem t12315_ok : checkTreeNode 11 72 7 [2,1,0,0,6,5,0,0,4,0] [] [] t12315 = true := by
  dsimp only [t12315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29808_ok,t29809_ok,t29810_ok,t29811_ok,t29812_ok,t29813_ok]
  decide +kernel
def t12314 : CertTree := (.branch false t29802 [(2,t29803),(4,t29804),(6,t29805),(7,t29806),(9,t29807)])
theorem t12314_ok : checkTreeNode 11 72 7 [2,1,0,6,0,5,0,0,4,0] [] [] t12314 = true := by
  dsimp only [t12314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29802_ok,t29803_ok,t29804_ok,t29805_ok,t29806_ok,t29807_ok]
  decide +kernel
def t12313 : CertTree := (.dual 4 [(1,p 0xa94a4933c73986962106),(1,p 0x2a52924cf1ce6162108)] [])
theorem t12313_ok : checkTreeNode 11 72 7 [2,1,6,0,0,5,0,0,4,0] [] [] t12313 = true := by
  decide +kernel
def t12312 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t12312_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,0,4,0] [6] [] t12312 = true := by
  decide +kernel
def t3846 : CertTree := (.branch false t12312 [(2,t12313),(3,t12314),(4,t12315),(6,t12316),(7,t12317),(9,t12318)])
theorem t3846_ok : checkTreeNode 11 72 6 [2,1,0,0,0,5,0,0,4,0] [] [] t3846 = true := by
  dsimp only [t3846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12312_ok,t12313_ok,t12314_ok,t12315_ok,t12316_ok,t12317_ok,t12318_ok]
  decide +kernel
end Pure11L72
