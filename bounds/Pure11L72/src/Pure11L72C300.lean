import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228168 : CertTree := (.conflictDup 3 7 7 9)
theorem t228168_ok : checkTreeNode 11 72 16 [3,5,0,1,11,2,7,15,6,4] [] [] t228168 = true := by
  decide +kernel
def t228167 : CertTree := (.conflictDup 1 3 4 7)
theorem t228167_ok : checkTreeNode 11 72 16 [3,5,15,1,11,2,7,0,6,4] [] [] t228167 = true := by
  decide +kernel
def t228166 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t228166_ok : checkTreeNode 11 72 16 [3,5,0,1,11,2,7,0,6,4] [15] [] t228166 = true := by
  decide +kernel
def t225163 : CertTree := (.branch false t228166 [(2,t228167),(7,t228168)])
theorem t225163_ok : checkTreeNode 11 72 15 [3,5,0,1,11,2,7,0,6,4] [] [] t225163 = true := by
  dsimp only [t225163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228166_ok,t228167_ok,t228168_ok]
  decide +kernel
def t218720 : CertTree := (.conflictDup 0 4 7 10)
theorem t218720_ok : checkTreeNode 11 72 14 [3,7,11,1,0,2,6,13,5,4] [] [] t218720 = true := by
  decide +kernel
def t218719 : CertTree := (.conflictDup 0 3 4 7)
theorem t218719_ok : checkTreeNode 11 72 14 [3,7,11,1,13,2,6,0,5,4] [] [] t218719 = true := by
  decide +kernel
def t218718 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218718_ok : checkTreeNode 11 72 14 [3,7,11,1,0,2,6,0,5,4] [13] [] t218718 = true := by
  decide +kernel
def t218717 : CertTree := (.conflictDup 0 4 7 9)
theorem t218717_ok : checkTreeNode 11 72 14 [3,8,6,1,0,2,10,13,5,4] [] [] t218717 = true := by
  decide +kernel
def t218716 : CertTree := (.conflictDup 1 4 4 6)
theorem t218716_ok : checkTreeNode 11 72 14 [3,8,6,1,13,2,10,0,5,4] [] [] t218716 = true := by
  decide +kernel
def t218715 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218715_ok : checkTreeNode 11 72 14 [3,8,6,1,0,2,10,0,5,4] [13] [] t218715 = true := by
  decide +kernel
def t218714 : CertTree := (.conflictDup 0 4 5 8)
theorem t218714_ok : checkTreeNode 11 72 14 [3,6,10,1,0,2,5,13,8,4] [] [] t218714 = true := by
  decide +kernel
def t218713 : CertTree := (.conflictDup 0 4 4 7)
theorem t218713_ok : checkTreeNode 11 72 14 [3,6,10,1,13,2,5,0,8,4] [] [] t218713 = true := by
  decide +kernel
def t218712 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218712_ok : checkTreeNode 11 72 14 [3,6,10,1,0,2,5,0,8,4] [13] [] t218712 = true := by
  decide +kernel
def t218711 : CertTree := (.advance 3 6 t225163)
theorem t218711_ok : checkTreeNode 11 72 14 [3,5,0,1,11,2,7,0,6,4] [] [] t218711 = true := by
  dsimp only [t218711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225163_ok]
  decide +kernel
def t218710 : CertTree := (.conflictDup 0 3 7 9)
theorem t218710_ok : checkTreeNode 11 72 14 [3,5,11,1,0,2,7,13,6,4] [] [] t218710 = true := by
  decide +kernel
def t218709 : CertTree := (.conflictDup 1 3 3 6)
theorem t218709_ok : checkTreeNode 11 72 14 [3,5,11,1,13,2,7,0,6,4] [] [] t218709 = true := by
  decide +kernel
def t218708 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218708_ok : checkTreeNode 11 72 14 [3,5,11,1,0,2,7,0,6,4] [13] [] t218708 = true := by
  decide +kernel
def t218707 : CertTree := (.conflictDup 1 4 7 9)
theorem t218707_ok : checkTreeNode 11 72 14 [3,5,11,1,0,2,7,13,4,6] [] [] t218707 = true := by
  decide +kernel
def t218706 : CertTree := (.conflictDup 1 3 3 6)
theorem t218706_ok : checkTreeNode 11 72 14 [3,5,11,1,13,2,7,0,4,6] [] [] t218706 = true := by
  decide +kernel
def t218705 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218705_ok : checkTreeNode 11 72 14 [3,5,11,1,0,2,7,0,4,6] [13] [] t218705 = true := by
  decide +kernel
def t204744 : CertTree := (.branch false t218718 [(4,t218719),(7,t218720)])
theorem t204744_ok : checkTreeNode 11 72 13 [3,7,11,1,0,2,6,0,5,4] [] [] t204744 = true := by
  dsimp only [t204744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218718_ok,t218719_ok,t218720_ok]
  decide +kernel
def t204743 : CertTree := (.branch false t218715 [(4,t218716),(7,t218717)])
theorem t204743_ok : checkTreeNode 11 72 13 [3,8,6,1,0,2,10,0,5,4] [] [] t204743 = true := by
  dsimp only [t204743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218715_ok,t218716_ok,t218717_ok]
  decide +kernel
def t204742 : CertTree := (.branch false t218712 [(4,t218713),(7,t218714)])
theorem t204742_ok : checkTreeNode 11 72 13 [3,6,10,1,0,2,5,0,8,4] [] [] t204742 = true := by
  dsimp only [t204742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218712_ok,t218713_ok,t218714_ok]
  decide +kernel
def t204741 : CertTree := (.conflictDup 4 7 7 10)
theorem t204741_ok : checkTreeNode 11 72 13 [3,5,0,1,12,2,7,11,6,4] [] [] t204741 = true := by
  decide +kernel
def t204740 : CertTree := (.conflictDup 0 4 7 10)
theorem t204740_ok : checkTreeNode 11 72 13 [3,5,12,1,0,2,7,11,6,4] [] [] t204740 = true := by
  decide +kernel
def t204739 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204739_ok : checkTreeNode 11 72 13 [3,5,0,1,0,2,7,11,6,4] [12] [] t204739 = true := by
  decide +kernel
def t204738 : CertTree := (.advance 4 6 t218711)
theorem t204738_ok : checkTreeNode 11 72 13 [3,5,0,1,11,2,7,0,6,4] [] [] t204738 = true := by
  dsimp only [t204738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218711_ok]
  decide +kernel
def t204737 : CertTree := (.branch false t218708 [(4,t218709),(7,t218710)])
theorem t204737_ok : checkTreeNode 11 72 13 [3,5,11,1,0,2,7,0,6,4] [] [] t204737 = true := by
  dsimp only [t204737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218708_ok,t218709_ok,t218710_ok]
  decide +kernel
def t204736 : CertTree := (.branch false t218705 [(4,t218706),(7,t218707)])
theorem t204736_ok : checkTreeNode 11 72 13 [3,5,11,1,0,2,7,0,4,6] [] [] t204736 = true := by
  dsimp only [t204736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218705_ok,t218706_ok,t218707_ok]
  decide +kernel
def t179525 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179525_ok : checkTreeNode 11 72 12 [3,7,0,1,0,2,6,11,5,4] [] [] t179525 = true := by
  decide +kernel
def t179524 : CertTree := (.dual 15 [(1,p 0x15290714830a41452083c718838c2)] [])
theorem t179524_ok : checkTreeNode 11 72 12 [3,7,0,1,11,2,6,0,5,4] [] [] t179524 = true := by
  decide +kernel
def t179523 : CertTree := (.advance 2 4 t204744)
theorem t179523_ok : checkTreeNode 11 72 12 [3,7,11,1,0,2,6,0,5,4] [] [] t179523 = true := by
  dsimp only [t179523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204744_ok]
  decide +kernel
def t179522 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t179522_ok : checkTreeNode 11 72 12 [3,7,0,1,0,2,6,0,5,4] [11] [] t179522 = true := by
  decide +kernel
def t179521 : CertTree := (.advance 5 7 t204743)
theorem t179521_ok : checkTreeNode 11 72 12 [3,8,6,1,0,2,10,0,5,4] [] [] t179521 = true := by
  dsimp only [t179521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204743_ok]
  decide +kernel
def t179520 : CertTree := (.advance 8 10 t204742)
theorem t179520_ok : checkTreeNode 11 72 12 [3,6,10,1,0,2,5,0,8,4] [] [] t179520 = true := by
  dsimp only [t179520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204742_ok]
  decide +kernel
def t179519 : CertTree := (.branch false t204739 [(2,t204740),(4,t204741)])
theorem t179519_ok : checkTreeNode 11 72 12 [3,5,0,1,0,2,7,11,6,4] [] [] t179519 = true := by
  dsimp only [t179519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204739_ok,t204740_ok,t204741_ok]
  decide +kernel
def t179518 : CertTree := (.advance 3 5 t204738)
theorem t179518_ok : checkTreeNode 11 72 12 [3,5,0,1,11,2,7,0,6,4] [] [] t179518 = true := by
  dsimp only [t179518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204738_ok]
  decide +kernel
def t179517 : CertTree := (.advance 2 4 t204737)
theorem t179517_ok : checkTreeNode 11 72 12 [3,5,11,1,0,2,7,0,6,4] [] [] t179517 = true := by
  dsimp only [t179517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204737_ok]
  decide +kernel
def t179516 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t179516_ok : checkTreeNode 11 72 12 [3,5,0,1,0,2,7,0,6,4] [11] [] t179516 = true := by
  decide +kernel
def t179515 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179515_ok : checkTreeNode 11 72 12 [3,5,0,1,0,2,7,11,4,6] [] [] t179515 = true := by
  decide +kernel
def t179514 : CertTree := (.dual 10005 [(667,p 0x1529071483094144a083c718838c2),(1333,p 0x4210)] [])
theorem t179514_ok : checkTreeNode 11 72 12 [3,5,0,1,11,2,7,0,4,6] [] [] t179514 = true := by
  decide +kernel
def t179513 : CertTree := (.advance 2 4 t204736)
theorem t179513_ok : checkTreeNode 11 72 12 [3,5,11,1,0,2,7,0,4,6] [] [] t179513 = true := by
  dsimp only [t179513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204736_ok]
  decide +kernel
def t179512 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t179512_ok : checkTreeNode 11 72 12 [3,5,0,1,0,2,7,0,4,6] [11] [] t179512 = true := by
  decide +kernel
def t145713 : CertTree := (.branch false t179522 [(2,t179523),(4,t179524),(7,t179525)])
theorem t145713_ok : checkTreeNode 11 72 11 [3,7,0,1,0,2,6,0,5,4] [] [] t145713 = true := by
  dsimp only [t145713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179522_ok,t179523_ok,t179524_ok,t179525_ok]
  decide +kernel
def t145712 : CertTree := (.conflictDup 1 4 7 9)
theorem t145712_ok : checkTreeNode 11 72 11 [3,8,6,1,0,2,0,10,5,4] [] [] t145712 = true := by
  decide +kernel
def t145711 : CertTree := (.advance 0 2 t179521)
theorem t145711_ok : checkTreeNode 11 72 11 [3,8,6,1,0,2,10,0,5,4] [] [] t145711 = true := by
  dsimp only [t145711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179521_ok]
  decide +kernel
def t145710 : CertTree := (.conflictDup 0 2 3 5)
theorem t145710_ok : checkTreeNode 11 72 11 [3,8,6,1,10,2,0,0,5,4] [] [] t145710 = true := by
  decide +kernel
def t145709 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t145709_ok : checkTreeNode 11 72 11 [3,8,6,1,0,2,0,0,5,4] [10] [] t145709 = true := by
  decide +kernel
def t145708 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t145708_ok : checkTreeNode 11 72 11 [3,6,0,1,0,2,5,10,8,4] [] [] t145708 = true := by
  decide +kernel
def t145707 : CertTree := (.conflictDup 4 6 8 10)
theorem t145707_ok : checkTreeNode 11 72 11 [3,6,0,1,10,2,5,0,8,4] [] [] t145707 = true := by
  decide +kernel
def t145706 : CertTree := (.advance 2 4 t179520)
theorem t145706_ok : checkTreeNode 11 72 11 [3,6,10,1,0,2,5,0,8,4] [] [] t145706 = true := by
  dsimp only [t145706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179520_ok]
  decide +kernel
def t145705 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t145705_ok : checkTreeNode 11 72 11 [3,6,0,1,0,2,5,0,8,4] [10] [] t145705 = true := by
  decide +kernel
def t145704 : CertTree := (.branch false t179516 [(2,t179517),(4,t179518),(7,t179519)])
theorem t145704_ok : checkTreeNode 11 72 11 [3,5,0,1,0,2,7,0,6,4] [] [] t145704 = true := by
  dsimp only [t145704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179516_ok,t179517_ok,t179518_ok,t179519_ok]
  decide +kernel
def t145703 : CertTree := (.branch false t179512 [(2,t179513),(4,t179514),(7,t179515)])
theorem t145703_ok : checkTreeNode 11 72 11 [3,5,0,1,0,2,7,0,4,6] [] [] t145703 = true := by
  dsimp only [t145703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179512_ok,t179513_ok,t179514_ok,t179515_ok]
  decide +kernel
def t106605 : CertTree := (.advance 0 2 t145713)
theorem t106605_ok : checkTreeNode 11 72 10 [3,7,0,1,0,2,6,0,5,4] [] [] t106605 = true := by
  dsimp only [t106605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145713_ok]
  decide +kernel
def t106604 : CertTree := (.branch false t145709 [(4,t145710),(6,t145711),(7,t145712)])
theorem t106604_ok : checkTreeNode 11 72 10 [3,8,6,1,0,2,0,0,5,4] [] [] t106604 = true := by
  dsimp only [t106604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145709_ok,t145710_ok,t145711_ok,t145712_ok]
  decide +kernel
def t106603 : CertTree := (.branch false t145705 [(2,t145706),(4,t145707),(7,t145708)])
theorem t106603_ok : checkTreeNode 11 72 10 [3,6,0,1,0,2,5,0,8,4] [] [] t106603 = true := by
  dsimp only [t106603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145705_ok,t145706_ok,t145707_ok,t145708_ok]
  decide +kernel
def t106602 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106602_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,9,7,6,4] [] [] t106602 = true := by
  decide +kernel
def t106601 : CertTree := (.conflictDup 3 5 8 10)
theorem t106601_ok : checkTreeNode 11 72 10 [3,5,0,1,9,2,0,7,6,4] [] [] t106601 = true := by
  decide +kernel
def t106600 : CertTree := (.conflictDup 2 4 8 10)
theorem t106600_ok : checkTreeNode 11 72 10 [3,5,9,1,0,2,0,7,6,4] [] [] t106600 = true := by
  decide +kernel
def t106599 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106599_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,0,7,6,4] [9] [] t106599 = true := by
  decide +kernel
def t106598 : CertTree := (.advance 8 10 t145704)
theorem t106598_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,7,0,6,4] [] [] t106598 = true := by
  dsimp only [t106598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145704_ok]
  decide +kernel
def t106597 : CertTree := (.conflictDup 5 7 8 10)
theorem t106597_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,9,6,7,4] [] [] t106597 = true := by
  decide +kernel
def t106596 : CertTree := (.conflictDup 4 6 8 10)
theorem t106596_ok : checkTreeNode 11 72 10 [3,5,0,1,9,2,0,6,7,4] [] [] t106596 = true := by
  decide +kernel
def t106595 : CertTree := (.conflictDup 0 3 7 10)
theorem t106595_ok : checkTreeNode 11 72 10 [3,5,9,1,0,2,0,6,7,4] [] [] t106595 = true := by
  decide +kernel
def t106594 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106594_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,0,6,7,4] [9] [] t106594 = true := by
  decide +kernel
def t106593 : CertTree := (.conflictDup 5 7 7 9)
theorem t106593_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,9,7,4,6] [] [] t106593 = true := by
  decide +kernel
def t106592 : CertTree := (.conflictDup 3 5 8 10)
theorem t106592_ok : checkTreeNode 11 72 10 [3,5,0,1,9,2,0,7,4,6] [] [] t106592 = true := by
  decide +kernel
def t106591 : CertTree := (.conflictDup 2 4 8 10)
theorem t106591_ok : checkTreeNode 11 72 10 [3,5,9,1,0,2,0,7,4,6] [] [] t106591 = true := by
  decide +kernel
def t106590 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106590_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,0,7,4,6] [9] [] t106590 = true := by
  decide +kernel
def t106589 : CertTree := (.advance 8 10 t145703)
theorem t106589_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,7,0,4,6] [] [] t106589 = true := by
  dsimp only [t106589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145703_ok]
  decide +kernel
def t106588 : CertTree := (.conflictDup 5 7 8 10)
theorem t106588_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,9,6,4,7] [] [] t106588 = true := by
  decide +kernel
def t106587 : CertTree := (.conflictDup 4 6 8 10)
theorem t106587_ok : checkTreeNode 11 72 10 [3,5,0,1,9,2,0,6,4,7] [] [] t106587 = true := by
  decide +kernel
def t106586 : CertTree := (.conflictDup 0 3 7 10)
theorem t106586_ok : checkTreeNode 11 72 10 [3,5,9,1,0,2,0,6,4,7] [] [] t106586 = true := by
  decide +kernel
def t106585 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106585_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,0,6,4,7] [9] [] t106585 = true := by
  decide +kernel
def t106584 : CertTree := (.conflictDup 6 8 8 10)
theorem t106584_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,9,4,7,6] [] [] t106584 = true := by
  decide +kernel
def t106583 : CertTree := (.conflictDup 4 6 7 9)
theorem t106583_ok : checkTreeNode 11 72 10 [3,5,0,1,9,2,0,4,7,6] [] [] t106583 = true := by
  decide +kernel
def t106582 : CertTree := (.conflictDup 0 3 7 10)
theorem t106582_ok : checkTreeNode 11 72 10 [3,5,9,1,0,2,0,4,7,6] [] [] t106582 = true := by
  decide +kernel
def t106581 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106581_ok : checkTreeNode 11 72 10 [3,5,0,1,0,2,0,4,7,6] [9] [] t106581 = true := by
  decide +kernel
def t67259 : CertTree := (.conflictDup 0 2 5 7)
theorem t67259_ok : checkTreeNode 11 72 9 [3,7,0,1,0,2,8,6,5,4] [] [] t67259 = true := by
  decide +kernel
def t67258 : CertTree := (.conflictDup 3 5 8 10)
theorem t67258_ok : checkTreeNode 11 72 9 [3,7,0,1,8,2,0,6,5,4] [] [] t67258 = true := by
  decide +kernel
def t67257 : CertTree := (.conflictDup 2 4 8 10)
theorem t67257_ok : checkTreeNode 11 72 9 [3,7,8,1,0,2,0,6,5,4] [] [] t67257 = true := by
  decide +kernel
def t67256 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67256_ok : checkTreeNode 11 72 9 [3,7,0,1,0,2,0,6,5,4] [8] [] t67256 = true := by
  decide +kernel
def t67255 : CertTree := (.advance 8 10 t106605)
theorem t67255_ok : checkTreeNode 11 72 9 [3,7,0,1,0,2,6,0,5,4] [] [] t67255 = true := by
  dsimp only [t67255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106605_ok]
  decide +kernel
def t67254 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t67254_ok : checkTreeNode 11 72 9 [3,0,6,1,0,2,0,8,5,4] [] [] t67254 = true := by
  decide +kernel
def t67253 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394818a3122082),(2,p 0x1084)] [])
theorem t67253_ok : checkTreeNode 11 72 9 [3,0,6,1,0,2,8,0,5,4] [] [] t67253 = true := by
  decide +kernel
def t67252 : CertTree := (.conflictDup 3 5 8 10)
theorem t67252_ok : checkTreeNode 11 72 9 [3,0,6,1,8,2,0,0,5,4] [] [] t67252 = true := by
  decide +kernel
def t67251 : CertTree := (.advance 8 10 t106604)
theorem t67251_ok : checkTreeNode 11 72 9 [3,8,6,1,0,2,0,0,5,4] [] [] t67251 = true := by
  dsimp only [t67251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106604_ok]
  decide +kernel
def t67250 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67250_ok : checkTreeNode 11 72 9 [3,0,6,1,0,2,0,0,5,4] [8] [] t67250 = true := by
  decide +kernel
def t67249 : CertTree := (.dual 20 [(1,p 0x2241482c518820c2),(1,p 0x1e394824418820c2),(1,p 0x1a314824418820c2)] [])
theorem t67249_ok : checkTreeNode 11 72 9 [3,6,0,1,0,2,8,5,7,4] [] [] t67249 = true := by
  decide +kernel
def t67248 : CertTree := (.conflictDup 3 6 8 10)
theorem t67248_ok : checkTreeNode 11 72 9 [3,6,0,1,8,2,0,5,7,4] [] [] t67248 = true := by
  decide +kernel
def t67247 : CertTree := (.conflictDup 0 2 2 4)
theorem t67247_ok : checkTreeNode 11 72 9 [3,6,8,1,0,2,0,5,7,4] [] [] t67247 = true := by
  decide +kernel
def t67246 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67246_ok : checkTreeNode 11 72 9 [3,6,0,1,0,2,0,5,7,4] [8] [] t67246 = true := by
  decide +kernel
def t67245 : CertTree := (.advance 0 2 t106603)
theorem t67245_ok : checkTreeNode 11 72 9 [3,6,0,1,0,2,5,0,8,4] [] [] t67245 = true := by
  dsimp only [t67245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106603_ok]
  decide +kernel
def t67244 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67244_ok : checkTreeNode 11 72 9 [3,6,0,1,0,2,5,8,0,4] [] [] t67244 = true := by
  decide +kernel
def t67243 : CertTree := (.conflictDup 0 2 3 5)
theorem t67243_ok : checkTreeNode 11 72 9 [3,6,0,1,8,2,5,0,0,4] [] [] t67243 = true := by
  decide +kernel
def t67242 : CertTree := (.conflictDup 0 2 2 4)
theorem t67242_ok : checkTreeNode 11 72 9 [3,6,8,1,0,2,5,0,0,4] [] [] t67242 = true := by
  decide +kernel
def t67241 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67241_ok : checkTreeNode 11 72 9 [3,6,0,1,0,2,5,0,0,4] [8] [] t67241 = true := by
  decide +kernel
def t67240 : CertTree := (.branch false t106599 [(2,t106600),(4,t106601),(6,t106602)])
theorem t67240_ok : checkTreeNode 11 72 9 [3,5,0,1,0,2,0,7,6,4] [] [] t67240 = true := by
  dsimp only [t67240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106599_ok,t106600_ok,t106601_ok,t106602_ok]
  decide +kernel
def t67239 : CertTree := (.advance 5 7 t106598)
theorem t67239_ok : checkTreeNode 11 72 9 [3,5,0,1,0,2,7,0,6,4] [] [] t67239 = true := by
  dsimp only [t67239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106598_ok]
  decide +kernel
def t67238 : CertTree := (.branch false t106594 [(2,t106595),(4,t106596),(6,t106597)])
theorem t67238_ok : checkTreeNode 11 72 9 [3,5,0,1,0,2,0,6,7,4] [] [] t67238 = true := by
  dsimp only [t67238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106594_ok,t106595_ok,t106596_ok,t106597_ok]
  decide +kernel
def t67237 : CertTree := (.branch false t106590 [(2,t106591),(4,t106592),(6,t106593)])
theorem t67237_ok : checkTreeNode 11 72 9 [3,5,0,1,0,2,0,7,4,6] [] [] t67237 = true := by
  dsimp only [t67237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106590_ok,t106591_ok,t106592_ok,t106593_ok]
  decide +kernel
def t67236 : CertTree := (.advance 5 7 t106589)
theorem t67236_ok : checkTreeNode 11 72 9 [3,5,0,1,0,2,7,0,4,6] [] [] t67236 = true := by
  dsimp only [t67236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106589_ok]
  decide +kernel
def t67235 : CertTree := (.branch false t106585 [(2,t106586),(4,t106587),(6,t106588)])
theorem t67235_ok : checkTreeNode 11 72 9 [3,5,0,1,0,2,0,6,4,7] [] [] t67235 = true := by
  dsimp only [t67235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106585_ok,t106586_ok,t106587_ok,t106588_ok]
  decide +kernel
def t67234 : CertTree := (.conflictDup 6 8 8 10)
theorem t67234_ok : checkTreeNode 11 72 9 [3,6,0,1,0,2,8,4,7,5] [] [] t67234 = true := by
  decide +kernel
def t67233 : CertTree := (.conflictDup 3 6 7 9)
theorem t67233_ok : checkTreeNode 11 72 9 [3,6,0,1,8,2,0,4,7,5] [] [] t67233 = true := by
  decide +kernel
def t67232 : CertTree := (.conflictDup 0 2 2 4)
theorem t67232_ok : checkTreeNode 11 72 9 [3,6,8,1,0,2,0,4,7,5] [] [] t67232 = true := by
  decide +kernel
def t67231 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67231_ok : checkTreeNode 11 72 9 [3,6,0,1,0,2,0,4,7,5] [8] [] t67231 = true := by
  decide +kernel
def t67230 : CertTree := (.conflictDup 0 2 5 7)
theorem t67230_ok : checkTreeNode 11 72 9 [3,7,0,1,0,2,8,4,5,6] [] [] t67230 = true := by
  decide +kernel
def t67229 : CertTree := (.conflictDup 3 6 8 10)
theorem t67229_ok : checkTreeNode 11 72 9 [3,7,0,1,8,2,0,4,5,6] [] [] t67229 = true := by
  decide +kernel
def t67228 : CertTree := (.conflictDup 1 3 7 10)
theorem t67228_ok : checkTreeNode 11 72 9 [3,7,8,1,0,2,0,4,5,6] [] [] t67228 = true := by
  decide +kernel
def t67227 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67227_ok : checkTreeNode 11 72 9 [3,7,0,1,0,2,0,4,5,6] [8] [] t67227 = true := by
  decide +kernel
def t67226 : CertTree := (.branch false t106581 [(2,t106582),(4,t106583),(6,t106584)])
theorem t67226_ok : checkTreeNode 11 72 9 [3,5,0,1,0,2,0,4,7,6] [] [] t67226 = true := by
  dsimp only [t67226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106581_ok,t106582_ok,t106583_ok,t106584_ok]
  decide +kernel
def t35742 : CertTree := (.conflictDup 5 7 8 10)
theorem t35742_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,7,6,5,4] [] [] t35742 = true := by
  decide +kernel
def t35741 : CertTree := (.conflictDup 4 6 8 10)
theorem t35741_ok : checkTreeNode 11 72 8 [3,0,0,1,7,2,0,6,5,4] [] [] t35741 = true := by
  decide +kernel
def t35740 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35740_ok : checkTreeNode 11 72 8 [3,0,7,1,0,2,0,6,5,4] [] [] t35740 = true := by
  decide +kernel
def t35739 : CertTree := (.branch false t67256 [(2,t67257),(4,t67258),(6,t67259)])
theorem t35739_ok : checkTreeNode 11 72 8 [3,7,0,1,0,2,0,6,5,4] [] [] t35739 = true := by
  dsimp only [t35739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67256_ok,t67257_ok,t67258_ok,t67259_ok]
  decide +kernel
def t35738 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35738_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,0,6,5,4] [7] [] t35738 = true := by
  decide +kernel
def t35737 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t35737_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,6,7,5,4] [] [] t35737 = true := by
  decide +kernel
def t35736 : CertTree := (.conflictDup 4 6 8 10)
theorem t35736_ok : checkTreeNode 11 72 8 [3,0,0,1,7,2,6,0,5,4] [] [] t35736 = true := by
  decide +kernel
def t35735 : CertTree := (.conflictDup 2 4 5 7)
theorem t35735_ok : checkTreeNode 11 72 8 [3,0,7,1,0,2,6,0,5,4] [] [] t35735 = true := by
  decide +kernel
def t35734 : CertTree := (.advance 5 7 t67255)
theorem t35734_ok : checkTreeNode 11 72 8 [3,7,0,1,0,2,6,0,5,4] [] [] t35734 = true := by
  dsimp only [t35734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67255_ok]
  decide +kernel
def t35733 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t35733_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,6,0,5,4] [7] [] t35733 = true := by
  decide +kernel
def t35732 : CertTree := (.branch false t67250 [(1,t67251),(4,t67252),(6,t67253),(7,t67254)])
theorem t35732_ok : checkTreeNode 11 72 8 [3,0,6,1,0,2,0,0,5,4] [] [] t35732 = true := by
  dsimp only [t35732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67250_ok,t67251_ok,t67252_ok,t67253_ok,t67254_ok]
  decide +kernel
def t35731 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t35731_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,7,5,6,4] [] [] t35731 = true := by
  decide +kernel
def t35730 : CertTree := (.conflictDup 3 6 8 10)
theorem t35730_ok : checkTreeNode 11 72 8 [3,0,0,1,7,2,0,5,6,4] [] [] t35730 = true := by
  decide +kernel
def t35729 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35729_ok : checkTreeNode 11 72 8 [3,0,7,1,0,2,0,5,6,4] [] [] t35729 = true := by
  decide +kernel
def t35728 : CertTree := (.conflictDup 0 2 8 10)
theorem t35728_ok : checkTreeNode 11 72 8 [3,7,0,1,0,2,0,5,6,4] [] [] t35728 = true := by
  decide +kernel
def t35727 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35727_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,0,5,6,4] [7] [] t35727 = true := by
  decide +kernel
def t35726 : CertTree := (.branch false t67246 [(2,t67247),(4,t67248),(6,t67249)])
theorem t35726_ok : checkTreeNode 11 72 8 [3,6,0,1,0,2,0,5,7,4] [] [] t35726 = true := by
  dsimp only [t35726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67246_ok,t67247_ok,t67248_ok,t67249_ok]
  decide +kernel
def t35725 : CertTree := (.conflictDup 0 2 5 7)
theorem t35725_ok : checkTreeNode 11 72 8 [3,6,0,1,0,2,7,5,0,4] [] [] t35725 = true := by
  decide +kernel
def t35724 : CertTree := (.conflictDup 0 2 4 6)
theorem t35724_ok : checkTreeNode 11 72 8 [3,6,0,1,7,2,0,5,0,4] [] [] t35724 = true := by
  decide +kernel
def t35723 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35723_ok : checkTreeNode 11 72 8 [3,6,7,1,0,2,0,5,0,4] [] [] t35723 = true := by
  decide +kernel
def t35722 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35722_ok : checkTreeNode 11 72 8 [3,6,0,1,0,2,0,5,0,4] [7] [] t35722 = true := by
  decide +kernel
def t35721 : CertTree := (.branch false t67241 [(2,t67242),(4,t67243),(7,t67244),(8,t67245)])
theorem t35721_ok : checkTreeNode 11 72 8 [3,6,0,1,0,2,5,0,0,4] [] [] t35721 = true := by
  dsimp only [t35721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67241_ok,t67242_ok,t67243_ok,t67244_ok,t67245_ok]
  decide +kernel
def t35720 : CertTree := (.advance 0 2 t67240)
theorem t35720_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,7,6,4] [] [] t35720 = true := by
  dsimp only [t35720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67240_ok]
  decide +kernel
def t35719 : CertTree := (.advance 0 2 t67239)
theorem t35719_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,7,0,6,4] [] [] t35719 = true := by
  dsimp only [t35719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67239_ok]
  decide +kernel
def t35718 : CertTree := (.conflictDup 3 6 8 10)
theorem t35718_ok : checkTreeNode 11 72 8 [3,5,0,1,7,2,0,0,6,4] [] [] t35718 = true := by
  decide +kernel
def t35717 : CertTree := (.conflictDup 0 2 2 4)
theorem t35717_ok : checkTreeNode 11 72 8 [3,5,7,1,0,2,0,0,6,4] [] [] t35717 = true := by
  decide +kernel
def t35716 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35716_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,0,6,4] [7] [] t35716 = true := by
  decide +kernel
def t35715 : CertTree := (.advance 0 2 t67238)
theorem t35715_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,6,7,4] [] [] t35715 = true := by
  dsimp only [t35715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67238_ok]
  decide +kernel
def t35714 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35714_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,7,6,0,4] [] [] t35714 = true := by
  decide +kernel
def t35713 : CertTree := (.conflictDup 0 2 3 5)
theorem t35713_ok : checkTreeNode 11 72 8 [3,5,0,1,7,2,0,6,0,4] [] [] t35713 = true := by
  decide +kernel
def t35712 : CertTree := (.conflictDup 0 2 2 4)
theorem t35712_ok : checkTreeNode 11 72 8 [3,5,7,1,0,2,0,6,0,4] [] [] t35712 = true := by
  decide +kernel
def t35711 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35711_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,6,0,4] [7] [] t35711 = true := by
  decide +kernel
def t35710 : CertTree := (.conflictDup 5 7 8 10)
theorem t35710_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,7,6,4,5] [] [] t35710 = true := by
  decide +kernel
def t35709 : CertTree := (.conflictDup 4 6 8 10)
theorem t35709_ok : checkTreeNode 11 72 8 [3,0,0,1,7,2,0,6,4,5] [] [] t35709 = true := by
  decide +kernel
def t35708 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35708_ok : checkTreeNode 11 72 8 [3,0,7,1,0,2,0,6,4,5] [] [] t35708 = true := by
  decide +kernel
def t35707 : CertTree := (.conflictDup 0 2 7 9)
theorem t35707_ok : checkTreeNode 11 72 8 [3,7,0,1,0,2,0,6,4,5] [] [] t35707 = true := by
  decide +kernel
def t35706 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35706_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,0,6,4,5] [7] [] t35706 = true := by
  decide +kernel
def t35705 : CertTree := (.conflictDup 5 7 7 9)
theorem t35705_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,7,5,4,6] [] [] t35705 = true := by
  decide +kernel
def t35704 : CertTree := (.conflictDup 3 6 8 10)
theorem t35704_ok : checkTreeNode 11 72 8 [3,0,0,1,7,2,0,5,4,6] [] [] t35704 = true := by
  decide +kernel
def t35703 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35703_ok : checkTreeNode 11 72 8 [3,0,7,1,0,2,0,5,4,6] [] [] t35703 = true := by
  decide +kernel
def t35702 : CertTree := (.conflictDup 0 2 8 10)
theorem t35702_ok : checkTreeNode 11 72 8 [3,7,0,1,0,2,0,5,4,6] [] [] t35702 = true := by
  decide +kernel
def t35701 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35701_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,0,5,4,6] [7] [] t35701 = true := by
  decide +kernel
def t35700 : CertTree := (.advance 0 2 t67237)
theorem t35700_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,7,4,6] [] [] t35700 = true := by
  dsimp only [t35700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67237_ok]
  decide +kernel
def t35699 : CertTree := (.advance 0 2 t67236)
theorem t35699_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,7,0,4,6] [] [] t35699 = true := by
  dsimp only [t35699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67236_ok]
  decide +kernel
def t35698 : CertTree := (.conflictDup 3 6 8 10)
theorem t35698_ok : checkTreeNode 11 72 8 [3,5,0,1,7,2,0,0,4,6] [] [] t35698 = true := by
  decide +kernel
def t35697 : CertTree := (.conflictDup 0 2 2 4)
theorem t35697_ok : checkTreeNode 11 72 8 [3,5,7,1,0,2,0,0,4,6] [] [] t35697 = true := by
  decide +kernel
def t35696 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35696_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,0,4,6] [7] [] t35696 = true := by
  decide +kernel
def t35695 : CertTree := (.advance 0 2 t67235)
theorem t35695_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,6,4,7] [] [] t35695 = true := by
  dsimp only [t35695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67235_ok]
  decide +kernel
def t35694 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t35694_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,7,6,4,0] [] [] t35694 = true := by
  decide +kernel
def t35693 : CertTree := (.conflictDup 3 6 7 9)
theorem t35693_ok : checkTreeNode 11 72 8 [3,5,0,1,7,2,0,6,4,0] [] [] t35693 = true := by
  decide +kernel
def t35692 : CertTree := (.conflictDup 0 2 2 4)
theorem t35692_ok : checkTreeNode 11 72 8 [3,5,7,1,0,2,0,6,4,0] [] [] t35692 = true := by
  decide +kernel
def t35691 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35691_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,6,4,0] [7] [] t35691 = true := by
  decide +kernel
def t35690 : CertTree := (.conflictDup 6 8 8 10)
theorem t35690_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,7,4,6,5] [] [] t35690 = true := by
  decide +kernel
def t35689 : CertTree := (.conflictDup 3 6 7 9)
theorem t35689_ok : checkTreeNode 11 72 8 [3,0,0,1,7,2,0,4,6,5] [] [] t35689 = true := by
  decide +kernel
def t35688 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35688_ok : checkTreeNode 11 72 8 [3,0,7,1,0,2,0,4,6,5] [] [] t35688 = true := by
  decide +kernel
def t35687 : CertTree := (.conflictDup 0 2 7 9)
theorem t35687_ok : checkTreeNode 11 72 8 [3,7,0,1,0,2,0,4,6,5] [] [] t35687 = true := by
  decide +kernel
def t35686 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35686_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,0,4,6,5] [7] [] t35686 = true := by
  decide +kernel
def t35685 : CertTree := (.branch false t67231 [(2,t67232),(4,t67233),(6,t67234)])
theorem t35685_ok : checkTreeNode 11 72 8 [3,6,0,1,0,2,0,4,7,5] [] [] t35685 = true := by
  dsimp only [t35685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67231_ok,t67232_ok,t67233_ok,t67234_ok]
  decide +kernel
def t35684 : CertTree := (.conflictDup 0 2 5 7)
theorem t35684_ok : checkTreeNode 11 72 8 [3,6,0,1,0,2,7,4,0,5] [] [] t35684 = true := by
  decide +kernel
def t35683 : CertTree := (.conflictDup 0 2 4 6)
theorem t35683_ok : checkTreeNode 11 72 8 [3,6,0,1,7,2,0,4,0,5] [] [] t35683 = true := by
  decide +kernel
def t35682 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35682_ok : checkTreeNode 11 72 8 [3,6,7,1,0,2,0,4,0,5] [] [] t35682 = true := by
  decide +kernel
def t35681 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35681_ok : checkTreeNode 11 72 8 [3,6,0,1,0,2,0,4,0,5] [7] [] t35681 = true := by
  decide +kernel
def t35680 : CertTree := (.conflictDup 6 8 8 10)
theorem t35680_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,7,4,5,6] [] [] t35680 = true := by
  decide +kernel
def t35679 : CertTree := (.conflictDup 4 6 7 9)
theorem t35679_ok : checkTreeNode 11 72 8 [3,0,0,1,7,2,0,4,5,6] [] [] t35679 = true := by
  decide +kernel
def t35678 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35678_ok : checkTreeNode 11 72 8 [3,0,7,1,0,2,0,4,5,6] [] [] t35678 = true := by
  decide +kernel
def t35677 : CertTree := (.branch false t67227 [(2,t67228),(4,t67229),(6,t67230)])
theorem t35677_ok : checkTreeNode 11 72 8 [3,7,0,1,0,2,0,4,5,6] [] [] t35677 = true := by
  dsimp only [t35677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67227_ok,t67228_ok,t67229_ok,t67230_ok]
  decide +kernel
def t35676 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35676_ok : checkTreeNode 11 72 8 [3,0,0,1,0,2,0,4,5,6] [7] [] t35676 = true := by
  decide +kernel
def t35675 : CertTree := (.advance 0 2 t67226)
theorem t35675_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,4,7,6] [] [] t35675 = true := by
  dsimp only [t35675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67226_ok]
  decide +kernel
def t35674 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35674_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,7,4,0,6] [] [] t35674 = true := by
  decide +kernel
def t35673 : CertTree := (.conflictDup 0 2 3 5)
theorem t35673_ok : checkTreeNode 11 72 8 [3,5,0,1,7,2,0,4,0,6] [] [] t35673 = true := by
  decide +kernel
def t35672 : CertTree := (.conflictDup 0 2 2 4)
theorem t35672_ok : checkTreeNode 11 72 8 [3,5,7,1,0,2,0,4,0,6] [] [] t35672 = true := by
  decide +kernel
def t35671 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35671_ok : checkTreeNode 11 72 8 [3,5,0,1,0,2,0,4,0,6] [7] [] t35671 = true := by
  decide +kernel
def t16219 : CertTree := (.branch false t35738 [(1,t35739),(2,t35740),(4,t35741),(6,t35742)])
theorem t16219_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,6,5,4] [] [] t16219 = true := by
  dsimp only [t16219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35738_ok,t35739_ok,t35740_ok,t35741_ok,t35742_ok]
  decide +kernel
def t16218 : CertTree := (.branch false t35733 [(1,t35734),(2,t35735),(4,t35736),(7,t35737)])
theorem t16218_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,6,0,5,4] [] [] t16218 = true := by
  dsimp only [t16218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35733_ok,t35734_ok,t35735_ok,t35736_ok,t35737_ok]
  decide +kernel
def t16217 : CertTree := (.conflictDup 3 6 8 10)
theorem t16217_ok : checkTreeNode 11 72 7 [3,0,0,1,6,2,0,0,5,4] [] [] t16217 = true := by
  decide +kernel
def t16216 : CertTree := (.advance 2 4 t35732)
theorem t16216_ok : checkTreeNode 11 72 7 [3,0,6,1,0,2,0,0,5,4] [] [] t16216 = true := by
  dsimp only [t16216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35732_ok]
  decide +kernel
def t16215 : CertTree := (.conflictDup 0 2 8 10)
theorem t16215_ok : checkTreeNode 11 72 7 [3,6,0,1,0,2,0,0,5,4] [] [] t16215 = true := by
  decide +kernel
def t16214 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16214_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,0,5,4] [6] [] t16214 = true := by
  decide +kernel
def t16213 : CertTree := (.branch false t35727 [(1,t35728),(2,t35729),(4,t35730),(6,t35731)])
theorem t16213_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,5,6,4] [] [] t16213 = true := by
  dsimp only [t16213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35727_ok,t35728_ok,t35729_ok,t35730_ok,t35731_ok]
  decide +kernel
def t16212 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16212_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,6,5,0,4] [] [] t16212 = true := by
  decide +kernel
def t16211 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16211_ok : checkTreeNode 11 72 7 [3,0,0,1,6,2,0,5,0,4] [] [] t16211 = true := by
  decide +kernel
def t16210 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16210_ok : checkTreeNode 11 72 7 [3,0,6,1,0,2,0,5,0,4] [] [] t16210 = true := by
  decide +kernel
def t16209 : CertTree := (.branch false t35722 [(2,t35723),(4,t35724),(6,t35725),(8,t35726)])
theorem t16209_ok : checkTreeNode 11 72 7 [3,6,0,1,0,2,0,5,0,4] [] [] t16209 = true := by
  dsimp only [t16209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35722_ok,t35723_ok,t35724_ok,t35725_ok,t35726_ok]
  decide +kernel
def t16208 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16208_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,5,0,4] [6] [] t16208 = true := by
  decide +kernel
def t16207 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082),(2,p 0x1084)] [])
theorem t16207_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,5,0,6,4] [] [] t16207 = true := by
  decide +kernel
def t16206 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16206_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,5,6,0,4] [] [] t16206 = true := by
  decide +kernel
def t16205 : CertTree := (.conflictDup 3 5 5 7)
theorem t16205_ok : checkTreeNode 11 72 7 [3,0,0,1,6,2,5,0,0,4] [] [] t16205 = true := by
  decide +kernel
def t16204 : CertTree := (.conflictDup 2 4 5 7)
theorem t16204_ok : checkTreeNode 11 72 7 [3,0,6,1,0,2,5,0,0,4] [] [] t16204 = true := by
  decide +kernel
def t16203 : CertTree := (.advance 5 7 t35721)
theorem t16203_ok : checkTreeNode 11 72 7 [3,6,0,1,0,2,5,0,0,4] [] [] t16203 = true := by
  dsimp only [t16203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35721_ok]
  decide +kernel
def t16202 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t16202_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,5,0,0,4] [6] [] t16202 = true := by
  decide +kernel
def t16201 : CertTree := (.branch false t35716 [(2,t35717),(4,t35718),(6,t35719),(7,t35720)])
theorem t16201_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,0,6,4] [] [] t16201 = true := by
  dsimp only [t16201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35716_ok,t35717_ok,t35718_ok,t35719_ok,t35720_ok]
  decide +kernel
def t16200 : CertTree := (.branch false t35711 [(2,t35712),(4,t35713),(6,t35714),(8,t35715)])
theorem t16200_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,6,0,4] [] [] t16200 = true := by
  dsimp only [t16200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35711_ok,t35712_ok,t35713_ok,t35714_ok,t35715_ok]
  decide +kernel
def t16199 : CertTree := (.conflictDup 0 2 5 7)
theorem t16199_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,6,0,0,4] [] [] t16199 = true := by
  decide +kernel
def t16198 : CertTree := (.conflictDup 0 2 4 6)
theorem t16198_ok : checkTreeNode 11 72 7 [3,5,0,1,6,2,0,0,0,4] [] [] t16198 = true := by
  decide +kernel
def t16197 : CertTree := (.dual 8 [(1,p 0x2aaa239cc3452902946),(1,p 0x551447398314a),(2,p 0x1344739c294a)] [])
theorem t16197_ok : checkTreeNode 11 72 7 [3,5,6,1,0,2,0,0,0,4] [] [] t16197 = true := by
  decide +kernel
def t16196 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16196_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,0,0,4] [6] [] t16196 = true := by
  decide +kernel
def t16195 : CertTree := (.branch false t35706 [(1,t35707),(2,t35708),(4,t35709),(6,t35710)])
theorem t16195_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,6,4,5] [] [] t16195 = true := by
  dsimp only [t16195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35706_ok,t35707_ok,t35708_ok,t35709_ok,t35710_ok]
  decide +kernel
def t16194 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082)] [])
theorem t16194_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,6,0,4,5] [] [] t16194 = true := by
  decide +kernel
def t16193 : CertTree := (.conflictDup 3 6 8 10)
theorem t16193_ok : checkTreeNode 11 72 7 [3,0,0,1,6,2,0,0,4,5] [] [] t16193 = true := by
  decide +kernel
def t16192 : CertTree := (.dual 10000 [(385,p 0x55324e61e394818a3122082),(769,p 0x55324e61a314818a3122082),(384,p 0x55120e61a314818a3122082),(770,p 0x739c1084)] [])
theorem t16192_ok : checkTreeNode 11 72 7 [3,0,6,1,0,2,0,0,4,5] [] [] t16192 = true := by
  decide +kernel
def t16191 : CertTree := (.conflictDup 0 2 8 10)
theorem t16191_ok : checkTreeNode 11 72 7 [3,6,0,1,0,2,0,0,4,5] [] [] t16191 = true := by
  decide +kernel
def t16190 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16190_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,0,4,5] [6] [] t16190 = true := by
  decide +kernel
def t16189 : CertTree := (.branch false t35701 [(1,t35702),(2,t35703),(4,t35704),(6,t35705)])
theorem t16189_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,5,4,6] [] [] t16189 = true := by
  dsimp only [t16189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35701_ok,t35702_ok,t35703_ok,t35704_ok,t35705_ok]
  decide +kernel
def t16188 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t16188_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,6,5,4,0] [] [] t16188 = true := by
  decide +kernel
def t16187 : CertTree := (.conflictDup 3 6 7 9)
theorem t16187_ok : checkTreeNode 11 72 7 [3,0,0,1,6,2,0,5,4,0] [] [] t16187 = true := by
  decide +kernel
def t16186 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t16186_ok : checkTreeNode 11 72 7 [3,0,6,1,0,2,0,5,4,0] [] [] t16186 = true := by
  decide +kernel
def t16185 : CertTree := (.conflictDup 0 2 7 9)
theorem t16185_ok : checkTreeNode 11 72 7 [3,6,0,1,0,2,0,5,4,0] [] [] t16185 = true := by
  decide +kernel
def t16184 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t16184_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,5,4,0] [6] [] t16184 = true := by
  decide +kernel
def t16183 : CertTree := (.branch false t35696 [(2,t35697),(4,t35698),(6,t35699),(7,t35700)])
theorem t16183_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,0,4,6] [] [] t16183 = true := by
  dsimp only [t16183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35696_ok,t35697_ok,t35698_ok,t35699_ok,t35700_ok]
  decide +kernel
def t16182 : CertTree := (.branch false t35691 [(2,t35692),(4,t35693),(6,t35694),(9,t35695)])
theorem t16182_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,6,4,0] [] [] t16182 = true := by
  dsimp only [t16182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35691_ok,t35692_ok,t35693_ok,t35694_ok,t35695_ok]
  decide +kernel
def t16181 : CertTree := (.conflictDup 0 2 5 7)
theorem t16181_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,6,0,4,0] [] [] t16181 = true := by
  decide +kernel
def t16180 : CertTree := (.conflictDup 0 2 4 6)
theorem t16180_ok : checkTreeNode 11 72 7 [3,5,0,1,6,2,0,0,4,0] [] [] t16180 = true := by
  decide +kernel
def t16179 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16179_ok : checkTreeNode 11 72 7 [3,5,6,1,0,2,0,0,4,0] [] [] t16179 = true := by
  decide +kernel
def t16178 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16178_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,0,4,0] [6] [] t16178 = true := by
  decide +kernel
def t16177 : CertTree := (.branch false t35686 [(1,t35687),(2,t35688),(4,t35689),(6,t35690)])
theorem t16177_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,4,6,5] [] [] t16177 = true := by
  dsimp only [t16177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35686_ok,t35687_ok,t35688_ok,t35689_ok,t35690_ok]
  decide +kernel
def t16176 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16176_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,6,4,0,5] [] [] t16176 = true := by
  decide +kernel
def t16175 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16175_ok : checkTreeNode 11 72 7 [3,0,0,1,6,2,0,4,0,5] [] [] t16175 = true := by
  decide +kernel
def t16174 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16174_ok : checkTreeNode 11 72 7 [3,0,6,1,0,2,0,4,0,5] [] [] t16174 = true := by
  decide +kernel
def t16173 : CertTree := (.branch false t35681 [(2,t35682),(4,t35683),(6,t35684),(8,t35685)])
theorem t16173_ok : checkTreeNode 11 72 7 [3,6,0,1,0,2,0,4,0,5] [] [] t16173 = true := by
  dsimp only [t16173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35681_ok,t35682_ok,t35683_ok,t35684_ok,t35685_ok]
  decide +kernel
def t16172 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16172_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,4,0,5] [6] [] t16172 = true := by
  decide +kernel
def t16171 : CertTree := (.branch false t35676 [(1,t35677),(2,t35678),(4,t35679),(6,t35680)])
theorem t16171_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,4,5,6] [] [] t16171 = true := by
  dsimp only [t16171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35676_ok,t35677_ok,t35678_ok,t35679_ok,t35680_ok]
  decide +kernel
def t16170 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t16170_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,6,4,5,0] [] [] t16170 = true := by
  decide +kernel
def t16169 : CertTree := (.conflictDup 3 6 7 9)
theorem t16169_ok : checkTreeNode 11 72 7 [3,0,0,1,6,2,0,4,5,0] [] [] t16169 = true := by
  decide +kernel
def t16168 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t16168_ok : checkTreeNode 11 72 7 [3,0,6,1,0,2,0,4,5,0] [] [] t16168 = true := by
  decide +kernel
def t16167 : CertTree := (.conflictDup 0 2 7 9)
theorem t16167_ok : checkTreeNode 11 72 7 [3,6,0,1,0,2,0,4,5,0] [] [] t16167 = true := by
  decide +kernel
def t16166 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t16166_ok : checkTreeNode 11 72 7 [3,0,0,1,0,2,0,4,5,0] [6] [] t16166 = true := by
  decide +kernel
def t16165 : CertTree := (.branch false t35671 [(2,t35672),(4,t35673),(6,t35674),(8,t35675)])
theorem t16165_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,4,0,6] [] [] t16165 = true := by
  dsimp only [t16165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35671_ok,t35672_ok,t35673_ok,t35674_ok,t35675_ok]
  decide +kernel
def t16164 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16164_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,4,6,0] [] [] t16164 = true := by
  decide +kernel
def t16163 : CertTree := (.conflictDup 0 2 5 7)
theorem t16163_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,6,4,0,0] [] [] t16163 = true := by
  decide +kernel
def t16162 : CertTree := (.conflictDup 0 2 4 6)
theorem t16162_ok : checkTreeNode 11 72 7 [3,5,0,1,6,2,0,4,0,0] [] [] t16162 = true := by
  decide +kernel
def t16161 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t16161_ok : checkTreeNode 11 72 7 [3,5,6,1,0,2,0,4,0,0] [] [] t16161 = true := by
  decide +kernel
def t16160 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t16160_ok : checkTreeNode 11 72 7 [3,5,0,1,0,2,0,4,0,0] [6] [] t16160 = true := by
  decide +kernel
def t5614 : CertTree := (.branch false t16214 [(1,t16215),(2,t16216),(4,t16217),(6,t16218),(7,t16219)])
theorem t5614_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,0,5,4] [] [] t5614 = true := by
  dsimp only [t5614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16214_ok,t16215_ok,t16216_ok,t16217_ok,t16218_ok,t16219_ok]
  decide +kernel
def t5613 : CertTree := (.branch false t16208 [(1,t16209),(2,t16210),(4,t16211),(6,t16212),(8,t16213)])
theorem t5613_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,5,0,4] [] [] t5613 = true := by
  dsimp only [t5613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16208_ok,t16209_ok,t16210_ok,t16211_ok,t16212_ok,t16213_ok]
  decide +kernel
def t5612 : CertTree := (.branch false t16202 [(1,t16203),(2,t16204),(4,t16205),(7,t16206),(8,t16207)])
theorem t5612_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,5,0,0,4] [] [] t5612 = true := by
  dsimp only [t5612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16202_ok,t16203_ok,t16204_ok,t16205_ok,t16206_ok,t16207_ok]
  decide +kernel
def t5611 : CertTree := (.dual 16 [(1,p 0x1555528e614728839079a3082),(1,p 0x1544739c38a1082),(2,p 0x54842038a1082)] [])
theorem t5611_ok : checkTreeNode 11 72 6 [3,0,0,1,5,2,0,0,0,4] [] [] t5611 = true := by
  decide +kernel
def t5610 : CertTree := (.dual 10002 [(392,p 0x1555524e61e394818a3122082),(196,p 0x1555324e61e394818a3122082),(392,p 0x1555324e61a314818a3122082),(491,p 0x1555120e61a314818a3122082),(294,p 0x1544f1ce6121082),(1176,p 0x4a52)] [])
theorem t5610_ok : checkTreeNode 11 72 6 [3,0,5,1,0,2,0,0,0,4] [] [] t5610 = true := by
  decide +kernel
def t5609 : CertTree := (.branch false t16196 [(2,t16197),(4,t16198),(6,t16199),(7,t16200),(8,t16201)])
theorem t5609_ok : checkTreeNode 11 72 6 [3,5,0,1,0,2,0,0,0,4] [] [] t5609 = true := by
  dsimp only [t5609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16196_ok,t16197_ok,t16198_ok,t16199_ok,t16200_ok,t16201_ok]
  decide +kernel
def t5608 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc4472906962882),(2,p 0x2aaaa41cc3c62905922082),(2,p 0x2aa9e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t5608_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,0,0,4] [5] [] t5608 = true := by
  decide +kernel
def t5607 : CertTree := (.branch false t16190 [(1,t16191),(2,t16192),(4,t16193),(6,t16194),(7,t16195)])
theorem t5607_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,0,4,5] [] [] t5607 = true := by
  dsimp only [t5607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16190_ok,t16191_ok,t16192_ok,t16193_ok,t16194_ok,t16195_ok]
  decide +kernel
def t5606 : CertTree := (.branch false t16184 [(1,t16185),(2,t16186),(4,t16187),(6,t16188),(9,t16189)])
theorem t5606_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,5,4,0] [] [] t5606 = true := by
  dsimp only [t5606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16184_ok,t16185_ok,t16186_ok,t16187_ok,t16188_ok,t16189_ok]
  decide +kernel
def t5605 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(1,p 0x294a0a1082)] [])
theorem t5605_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,5,0,4,0] [] [] t5605 = true := by
  decide +kernel
def t5604 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t5604_ok : checkTreeNode 11 72 6 [3,0,0,1,5,2,0,0,4,0] [] [] t5604 = true := by
  decide +kernel
def t5603 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t5603_ok : checkTreeNode 11 72 6 [3,0,5,1,0,2,0,0,4,0] [] [] t5603 = true := by
  decide +kernel
def t5602 : CertTree := (.branch false t16178 [(2,t16179),(4,t16180),(6,t16181),(7,t16182),(9,t16183)])
theorem t5602_ok : checkTreeNode 11 72 6 [3,5,0,1,0,2,0,0,4,0] [] [] t5602 = true := by
  dsimp only [t5602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16178_ok,t16179_ok,t16180_ok,t16181_ok,t16182_ok,t16183_ok]
  decide +kernel
def t5601 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t5601_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,0,4,0] [5] [] t5601 = true := by
  decide +kernel
def t5600 : CertTree := (.branch false t16172 [(1,t16173),(2,t16174),(4,t16175),(6,t16176),(8,t16177)])
theorem t5600_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,4,0,5] [] [] t5600 = true := by
  dsimp only [t5600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16172_ok,t16173_ok,t16174_ok,t16175_ok,t16176_ok,t16177_ok]
  decide +kernel
def t5599 : CertTree := (.branch false t16166 [(1,t16167),(2,t16168),(4,t16169),(6,t16170),(9,t16171)])
theorem t5599_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,4,5,0] [] [] t5599 = true := by
  dsimp only [t5599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16166_ok,t16167_ok,t16168_ok,t16169_ok,t16170_ok,t16171_ok]
  decide +kernel
def t5598 : CertTree := (.dual 10001 [(263,p 0x2aa94940a49c524c4472906962882),(1053,p 0x1554a4a0524e3c62905922082),(789,p 0x2a525214a50a1082),(2895,p 0x5294)] [])
theorem t5598_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,5,4,0,0] [] [] t5598 = true := by
  decide +kernel
def t5597 : CertTree := (.dual 9998 [(816,p 0x2aa94941524e61072883906962882),(102,p 0x2aa94941520e60e72873905962882),(102,p 0x2aa94940839c5962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t5597_ok : checkTreeNode 11 72 6 [3,0,0,1,5,2,0,4,0,0] [] [] t5597 = true := by
  decide +kernel
def t5596 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t5596_ok : checkTreeNode 11 72 6 [3,0,5,1,0,2,0,4,0,0] [] [] t5596 = true := by
  decide +kernel
def t5595 : CertTree := (.branch false t16160 [(2,t16161),(4,t16162),(6,t16163),(8,t16164),(9,t16165)])
theorem t5595_ok : checkTreeNode 11 72 6 [3,5,0,1,0,2,0,4,0,0] [] [] t5595 = true := by
  dsimp only [t5595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16160_ok,t16161_ok,t16162_ok,t16163_ok,t16164_ok,t16165_ok]
  decide +kernel
def t5594 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t5594_ok : checkTreeNode 11 72 6 [3,0,0,1,0,2,0,4,0,0] [5] [] t5594 = true := by
  decide +kernel
def t1538 : CertTree := (.dual 30 [(1,p 0x55554a39888e520d2cb),(2,p 0x55554839878c520b249),(2,p 0x5553c739868a52071c7),(1,p 0x14948739c294a145),(9,p 0x3)] [])
theorem t1538_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,0,0,3] [4] [] t1538 = true := by
  decide +kernel
def t1513 : CertTree := (.branch false t5608 [(1,t5609),(2,t5610),(4,t5611),(6,t5612),(7,t5613),(8,t5614)])
theorem t1513_ok : checkTreeNode 11 72 5 [3,0,0,1,0,2,0,0,0,4] [] [] t1513 = true := by
  dsimp only [t1513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5608_ok,t5609_ok,t5610_ok,t5611_ok,t5612_ok,t5613_ok,t5614_ok]
  decide +kernel
def t1512 : CertTree := (.branch false t5601 [(1,t5602),(2,t5603),(4,t5604),(6,t5605),(7,t5606),(9,t5607)])
theorem t1512_ok : checkTreeNode 11 72 5 [3,0,0,1,0,2,0,0,4,0] [] [] t1512 = true := by
  dsimp only [t1512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5601_ok,t5602_ok,t5603_ok,t5604_ok,t5605_ok,t5606_ok,t5607_ok]
  decide +kernel
def t1511 : CertTree := (.branch false t5594 [(1,t5595),(2,t5596),(4,t5597),(6,t5598),(8,t5599),(9,t5600)])
theorem t1511_ok : checkTreeNode 11 72 5 [3,0,0,1,0,2,0,4,0,0] [] [] t1511 = true := by
  dsimp only [t1511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5594_ok,t5595_ok,t5596_ok,t5597_ok,t5598_ok,t5599_ok,t5600_ok]
  decide +kernel
end Pure11L72
