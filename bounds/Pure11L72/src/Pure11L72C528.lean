import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229321 : CertTree := (.conflictDup 2 4 6 9)
theorem t229321_ok : checkTreeNode 11 72 17 [1,11,16,6,9,4,14,3,5,2] [] [] t229321 = true := by
  decide +kernel
def t229320 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229320_ok : checkTreeNode 11 72 17 [1,11,0,6,9,4,14,3,5,2] [16] [] t229320 = true := by
  decide +kernel
def t229319 : CertTree := (.conflictDup 0 3 6 10)
theorem t229319_ok : checkTreeNode 11 72 17 [1,11,14,6,9,4,16,3,5,2] [] [] t229319 = true := by
  decide +kernel
def t229318 : CertTree := (.dual 1 [] [])
theorem t229318_ok : checkTreeNode 11 72 17 [1,11,14,6,9,4,0,3,5,2] [16] [] t229318 = true := by
  decide +kernel
def t227313 : CertTree := (.branch false t229320 [(2,t229321)])
theorem t227313_ok : checkTreeNode 11 72 16 [1,11,0,6,9,4,14,3,5,2] [] [] t227313 = true := by
  dsimp only [t227313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229320_ok,t229321_ok]
  decide +kernel
def t227312 : CertTree := (.branch false t229318 [(6,t229319)])
theorem t227312_ok : checkTreeNode 11 72 16 [1,11,14,6,9,4,0,3,5,2] [] [] t227312 = true := by
  dsimp only [t227312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229318_ok,t229319_ok]
  decide +kernel
def t227311 : CertTree := (.conflictDup 3 5 6 9)
theorem t227311_ok : checkTreeNode 11 72 16 [1,11,6,14,9,4,15,3,5,2] [] [] t227311 = true := by
  decide +kernel
def t227310 : CertTree := (.dual 3 [(1,p 0x2239cc)] [])
theorem t227310_ok : checkTreeNode 11 72 16 [1,11,6,14,9,4,0,3,5,2] [15] [] t227310 = true := by
  decide +kernel
def t227309 : CertTree := (.conflictDup 1 3 8 10)
theorem t227309_ok : checkTreeNode 11 72 16 [1,6,11,13,10,4,5,3,15,2] [] [] t227309 = true := by
  decide +kernel
def t227308 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t227308_ok : checkTreeNode 11 72 16 [1,6,11,13,10,4,5,3,0,2] [15] [] t227308 = true := by
  decide +kernel
def t223581 : CertTree := (.advance 3 5 t227313)
theorem t223581_ok : checkTreeNode 11 72 15 [1,11,0,6,9,4,14,3,5,2] [] [] t223581 = true := by
  dsimp only [t223581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227313_ok]
  decide +kernel
def t223580 : CertTree := (.advance 3 5 t227312)
theorem t223580_ok : checkTreeNode 11 72 15 [1,11,14,6,9,4,0,3,5,2] [] [] t223580 = true := by
  dsimp only [t223580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227312_ok]
  decide +kernel
def t223579 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223579_ok : checkTreeNode 11 72 15 [1,11,0,6,9,4,0,3,5,2] [14] [] t223579 = true := by
  decide +kernel
def t223578 : CertTree := (.conflictDup 4 6 6 8)
theorem t223578_ok : checkTreeNode 11 72 15 [1,11,9,6,13,4,14,3,5,2] [] [] t223578 = true := by
  decide +kernel
def t223577 : CertTree := (.dual 8 [(1,p 0x2a51cc)] [])
theorem t223577_ok : checkTreeNode 11 72 15 [1,11,9,6,13,4,0,3,5,2] [14] [] t223577 = true := by
  decide +kernel
def t223576 : CertTree := (.conflictDup 1 3 6 8)
theorem t223576_ok : checkTreeNode 11 72 15 [1,11,6,0,9,4,14,3,5,2] [] [] t223576 = true := by
  decide +kernel
def t223575 : CertTree := (.branch false t227310 [(6,t227311)])
theorem t223575_ok : checkTreeNode 11 72 15 [1,11,6,14,9,4,0,3,5,2] [] [] t223575 = true := by
  dsimp only [t223575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227310_ok,t227311_ok]
  decide +kernel
def t223574 : CertTree := (.dual 10 [(1,p 0x2a51cc20e51a2906),(5,p 0x2108)] [])
theorem t223574_ok : checkTreeNode 11 72 15 [1,11,6,0,9,4,0,3,5,2] [14] [] t223574 = true := by
  decide +kernel
def t223573 : CertTree := (.conflictDup 1 3 8 10)
theorem t223573_ok : checkTreeNode 11 72 15 [1,10,6,7,0,4,5,3,14,2] [] [] t223573 = true := by
  decide +kernel
def t223572 : CertTree := (.conflictDup 1 4 4 7)
theorem t223572_ok : checkTreeNode 11 72 15 [1,10,6,7,14,4,5,3,0,2] [] [] t223572 = true := by
  decide +kernel
def t223571 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t223571_ok : checkTreeNode 11 72 15 [1,10,6,7,0,4,5,3,0,2] [14] [] t223571 = true := by
  decide +kernel
def t223570 : CertTree := (.branch false t227308 [(8,t227309)])
theorem t223570_ok : checkTreeNode 11 72 15 [1,6,11,13,10,4,5,3,0,2] [] [] t223570 = true := by
  dsimp only [t223570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227308_ok,t227309_ok]
  decide +kernel
def t223569 : CertTree := (.conflictDup 3 5 6 8)
theorem t223569_ok : checkTreeNode 11 72 15 [1,6,0,12,5,4,14,3,8,2] [] [] t223569 = true := by
  decide +kernel
def t223568 : CertTree := (.conflictDup 0 3 3 6)
theorem t223568_ok : checkTreeNode 11 72 15 [1,6,14,12,5,4,0,3,8,2] [] [] t223568 = true := by
  decide +kernel
def t223567 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t223567_ok : checkTreeNode 11 72 15 [1,6,0,12,5,4,0,3,8,2] [14] [] t223567 = true := by
  decide +kernel
def t223566 : CertTree := (.conflictDup 1 3 5 7)
theorem t223566_ok : checkTreeNode 11 72 15 [1,6,12,0,5,4,14,3,8,2] [] [] t223566 = true := by
  decide +kernel
def t223565 : CertTree := (.conflictDup 0 3 3 5)
theorem t223565_ok : checkTreeNode 11 72 15 [1,6,12,14,5,4,0,3,8,2] [] [] t223565 = true := by
  decide +kernel
def t223564 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t223564_ok : checkTreeNode 11 72 15 [1,6,12,0,5,4,0,3,8,2] [14] [] t223564 = true := by
  decide +kernel
def t214709 : CertTree := (.branch false t223579 [(2,t223580),(6,t223581)])
theorem t214709_ok : checkTreeNode 11 72 14 [1,11,0,6,9,4,0,3,5,2] [] [] t214709 = true := by
  dsimp only [t214709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223579_ok,t223580_ok,t223581_ok]
  decide +kernel
def t214708 : CertTree := (.conflictDup 0 3 6 9)
theorem t214708_ok : checkTreeNode 11 72 14 [1,11,9,6,0,4,13,3,5,2] [] [] t214708 = true := by
  decide +kernel
def t214707 : CertTree := (.branch false t223577 [(6,t223578)])
theorem t214707_ok : checkTreeNode 11 72 14 [1,11,9,6,13,4,0,3,5,2] [] [] t214707 = true := by
  dsimp only [t214707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223577_ok,t223578_ok]
  decide +kernel
def t214706 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t214706_ok : checkTreeNode 11 72 14 [1,11,9,6,0,4,0,3,5,2] [13] [] t214706 = true := by
  decide +kernel
def t214705 : CertTree := (.branch false t223574 [(3,t223575),(6,t223576)])
theorem t214705_ok : checkTreeNode 11 72 14 [1,11,6,0,9,4,0,3,5,2] [] [] t214705 = true := by
  dsimp only [t214705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223574_ok,t223575_ok,t223576_ok]
  decide +kernel
def t214704 : CertTree := (.conflictDup 0 4 5 10)
theorem t214704_ok : checkTreeNode 11 72 14 [1,11,6,9,0,4,13,3,5,2] [] [] t214704 = true := by
  decide +kernel
def t214703 : CertTree := (.conflictDup 1 3 4 6)
theorem t214703_ok : checkTreeNode 11 72 14 [1,11,6,9,13,4,0,3,5,2] [] [] t214703 = true := by
  decide +kernel
def t214702 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t214702_ok : checkTreeNode 11 72 14 [1,11,6,9,0,4,0,3,5,2] [13] [] t214702 = true := by
  decide +kernel
def t214701 : CertTree := (.branch false t223571 [(4,t223572),(8,t223573)])
theorem t214701_ok : checkTreeNode 11 72 14 [1,10,6,7,0,4,5,3,0,2] [] [] t214701 = true := by
  dsimp only [t214701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223571_ok,t223572_ok,t223573_ok]
  decide +kernel
def t214700 : CertTree := (.conflictDup 3 5 6 9)
theorem t214700_ok : checkTreeNode 11 72 14 [1,6,0,11,10,4,5,3,13,2] [] [] t214700 = true := by
  decide +kernel
def t214699 : CertTree := (.conflictDup 1 3 4 7)
theorem t214699_ok : checkTreeNode 11 72 14 [1,6,13,11,10,4,5,3,0,2] [] [] t214699 = true := by
  decide +kernel
def t214698 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t214698_ok : checkTreeNode 11 72 14 [1,6,0,11,10,4,5,3,0,2] [13] [] t214698 = true := by
  decide +kernel
def t214697 : CertTree := (.conflictDup 0 3 7 10)
theorem t214697_ok : checkTreeNode 11 72 14 [1,6,11,0,10,4,5,3,13,2] [] [] t214697 = true := by
  decide +kernel
def t214696 : CertTree := (.advance 4 6 t223570)
theorem t214696_ok : checkTreeNode 11 72 14 [1,6,11,13,10,4,5,3,0,2] [] [] t214696 = true := by
  dsimp only [t214696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223570_ok]
  decide +kernel
def t214695 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214695_ok : checkTreeNode 11 72 14 [1,6,11,0,10,4,5,3,0,2] [13] [] t214695 = true := by
  decide +kernel
def t214694 : CertTree := (.conflictDup 4 6 8 10)
theorem t214694_ok : checkTreeNode 11 72 14 [1,6,0,10,11,4,5,3,13,2] [] [] t214694 = true := by
  decide +kernel
def t214693 : CertTree := (.conflictDup 2 4 4 8)
theorem t214693_ok : checkTreeNode 11 72 14 [1,6,13,10,11,4,5,3,0,2] [] [] t214693 = true := by
  decide +kernel
def t214692 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t214692_ok : checkTreeNode 11 72 14 [1,6,0,10,11,4,5,3,0,2] [13] [] t214692 = true := by
  decide +kernel
def t214691 : CertTree := (.conflictDup 0 3 7 10)
theorem t214691_ok : checkTreeNode 11 72 14 [1,6,11,10,0,4,5,3,13,2] [] [] t214691 = true := by
  decide +kernel
def t214690 : CertTree := (.conflictDup 1 3 4 6)
theorem t214690_ok : checkTreeNode 11 72 14 [1,6,11,10,13,4,5,3,0,2] [] [] t214690 = true := by
  decide +kernel
def t214689 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t214689_ok : checkTreeNode 11 72 14 [1,6,11,10,0,4,5,3,0,2] [13] [] t214689 = true := by
  decide +kernel
def t214688 : CertTree := (.conflictDup 4 6 8 10)
theorem t214688_ok : checkTreeNode 11 72 14 [1,6,10,0,11,4,5,3,13,2] [] [] t214688 = true := by
  decide +kernel
def t214687 : CertTree := (.conflictDup 2 4 4 8)
theorem t214687_ok : checkTreeNode 11 72 14 [1,6,10,13,11,4,5,3,0,2] [] [] t214687 = true := by
  decide +kernel
def t214686 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214686_ok : checkTreeNode 11 72 14 [1,6,10,0,11,4,5,3,0,2] [13] [] t214686 = true := by
  decide +kernel
def t214685 : CertTree := (.conflictDup 1 3 7 9)
theorem t214685_ok : checkTreeNode 11 72 14 [1,6,10,11,0,4,5,3,13,2] [] [] t214685 = true := by
  decide +kernel
def t214684 : CertTree := (.conflictDup 0 3 4 6)
theorem t214684_ok : checkTreeNode 11 72 14 [1,6,10,11,13,4,5,3,0,2] [] [] t214684 = true := by
  decide +kernel
def t214683 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t214683_ok : checkTreeNode 11 72 14 [1,6,10,11,0,4,5,3,0,2] [13] [] t214683 = true := by
  decide +kernel
def t214682 : CertTree := (.branch false t223567 [(2,t223568),(6,t223569)])
theorem t214682_ok : checkTreeNode 11 72 14 [1,6,0,12,5,4,0,3,8,2] [] [] t214682 = true := by
  dsimp only [t214682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223567_ok,t223568_ok,t223569_ok]
  decide +kernel
def t214681 : CertTree := (.branch false t223564 [(3,t223565),(6,t223566)])
theorem t214681_ok : checkTreeNode 11 72 14 [1,6,12,0,5,4,0,3,8,2] [] [] t214681 = true := by
  dsimp only [t214681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223564_ok,t223565_ok,t223566_ok]
  decide +kernel
def t214680 : CertTree := (.conflictDup 2 5 6 9)
theorem t214680_ok : checkTreeNode 11 72 14 [1,0,7,5,10,4,13,3,6,2] [] [] t214680 = true := by
  decide +kernel
def t214679 : CertTree := (.conflictDup 0 2 4 6)
theorem t214679_ok : checkTreeNode 11 72 14 [1,13,7,5,10,4,0,3,6,2] [] [] t214679 = true := by
  decide +kernel
def t214678 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t214678_ok : checkTreeNode 11 72 14 [1,0,7,5,10,4,0,3,6,2] [13] [] t214678 = true := by
  decide +kernel
def t196537 : CertTree := (.conflictDup 3 5 6 8)
theorem t196537_ok : checkTreeNode 11 72 13 [1,0,11,6,9,4,12,3,5,2] [] [] t196537 = true := by
  decide +kernel
def t196536 : CertTree := (.conflictDup 0 2 4 6)
theorem t196536_ok : checkTreeNode 11 72 13 [1,12,11,6,9,4,0,3,5,2] [] [] t196536 = true := by
  decide +kernel
def t196535 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t196535_ok : checkTreeNode 11 72 13 [1,0,11,6,9,4,0,3,5,2] [12] [] t196535 = true := by
  decide +kernel
def t196534 : CertTree := (.advance 4 6 t214709)
theorem t196534_ok : checkTreeNode 11 72 13 [1,11,0,6,9,4,0,3,5,2] [] [] t196534 = true := by
  dsimp only [t196534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214709_ok]
  decide +kernel
def t196533 : CertTree := (.branch false t214706 [(4,t214707),(6,t214708)])
theorem t196533_ok : checkTreeNode 11 72 13 [1,11,9,6,0,4,0,3,5,2] [] [] t196533 = true := by
  dsimp only [t196533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214706_ok,t214707_ok,t214708_ok]
  decide +kernel
def t196532 : CertTree := (.conflictDup 3 5 6 9)
theorem t196532_ok : checkTreeNode 11 72 13 [1,0,6,11,9,4,12,3,5,2] [] [] t196532 = true := by
  decide +kernel
def t196531 : CertTree := (.conflictDup 0 2 4 6)
theorem t196531_ok : checkTreeNode 11 72 13 [1,12,6,11,9,4,0,3,5,2] [] [] t196531 = true := by
  decide +kernel
def t196530 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196530_ok : checkTreeNode 11 72 13 [1,0,6,11,9,4,0,3,5,2] [12] [] t196530 = true := by
  decide +kernel
def t196529 : CertTree := (.advance 4 6 t214705)
theorem t196529_ok : checkTreeNode 11 72 13 [1,11,6,0,9,4,0,3,5,2] [] [] t196529 = true := by
  dsimp only [t196529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214705_ok]
  decide +kernel
def t196528 : CertTree := (.branch false t214702 [(4,t214703),(6,t214704)])
theorem t196528_ok : checkTreeNode 11 72 13 [1,11,6,9,0,4,0,3,5,2] [] [] t196528 = true := by
  dsimp only [t196528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214702_ok,t214703_ok,t214704_ok]
  decide +kernel
def t196527 : CertTree := (.advance 2 4 t214701)
theorem t196527_ok : checkTreeNode 11 72 13 [1,10,6,7,0,4,5,3,0,2] [] [] t196527 = true := by
  dsimp only [t196527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214701_ok]
  decide +kernel
def t196526 : CertTree := (.branch false t214698 [(2,t214699),(8,t214700)])
theorem t196526_ok : checkTreeNode 11 72 13 [1,6,0,11,10,4,5,3,0,2] [] [] t196526 = true := by
  dsimp only [t196526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214698_ok,t214699_ok,t214700_ok]
  decide +kernel
def t196525 : CertTree := (.branch false t214695 [(3,t214696),(8,t214697)])
theorem t196525_ok : checkTreeNode 11 72 13 [1,6,11,0,10,4,5,3,0,2] [] [] t196525 = true := by
  dsimp only [t196525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214695_ok,t214696_ok,t214697_ok]
  decide +kernel
def t196524 : CertTree := (.branch false t214692 [(2,t214693),(8,t214694)])
theorem t196524_ok : checkTreeNode 11 72 13 [1,6,0,10,11,4,5,3,0,2] [] [] t196524 = true := by
  dsimp only [t196524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214692_ok,t214693_ok,t214694_ok]
  decide +kernel
def t196523 : CertTree := (.branch false t214689 [(4,t214690),(8,t214691)])
theorem t196523_ok : checkTreeNode 11 72 13 [1,6,11,10,0,4,5,3,0,2] [] [] t196523 = true := by
  dsimp only [t196523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214689_ok,t214690_ok,t214691_ok]
  decide +kernel
def t196522 : CertTree := (.branch false t214686 [(3,t214687),(8,t214688)])
theorem t196522_ok : checkTreeNode 11 72 13 [1,6,10,0,11,4,5,3,0,2] [] [] t196522 = true := by
  dsimp only [t196522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214686_ok,t214687_ok,t214688_ok]
  decide +kernel
def t196521 : CertTree := (.branch false t214683 [(4,t214684),(8,t214685)])
theorem t196521_ok : checkTreeNode 11 72 13 [1,6,10,11,0,4,5,3,0,2] [] [] t196521 = true := by
  dsimp only [t196521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214683_ok,t214684_ok,t214685_ok]
  decide +kernel
def t196520 : CertTree := (.conflictDup 5 7 8 10)
theorem t196520_ok : checkTreeNode 11 72 13 [1,7,0,6,5,4,10,3,12,2] [] [] t196520 = true := by
  decide +kernel
def t196519 : CertTree := (.conflictDup 1 3 4 7)
theorem t196519_ok : checkTreeNode 11 72 13 [1,7,12,6,5,4,10,3,0,2] [] [] t196519 = true := by
  decide +kernel
def t196518 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196518_ok : checkTreeNode 11 72 13 [1,7,0,6,5,4,10,3,0,2] [12] [] t196518 = true := by
  decide +kernel
def t196517 : CertTree := (.conflictDup 1 3 7 10)
theorem t196517_ok : checkTreeNode 11 72 13 [1,7,10,6,5,4,0,3,12,2] [] [] t196517 = true := by
  decide +kernel
def t196516 : CertTree := (.conflictDup 3 6 6 8)
theorem t196516_ok : checkTreeNode 11 72 13 [1,7,10,6,5,4,12,3,0,2] [] [] t196516 = true := by
  decide +kernel
def t196515 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t196515_ok : checkTreeNode 11 72 13 [1,7,10,6,5,4,0,3,0,2] [12] [] t196515 = true := by
  decide +kernel
def t196514 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t196514_ok : checkTreeNode 11 72 13 [1,6,0,0,5,4,12,3,8,2] [] [] t196514 = true := by
  decide +kernel
def t196513 : CertTree := (.advance 7 10 t214682)
theorem t196513_ok : checkTreeNode 11 72 13 [1,6,0,12,5,4,0,3,8,2] [] [] t196513 = true := by
  dsimp only [t196513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214682_ok]
  decide +kernel
def t196512 : CertTree := (.advance 7 10 t214681)
theorem t196512_ok : checkTreeNode 11 72 13 [1,6,12,0,5,4,0,3,8,2] [] [] t196512 = true := by
  dsimp only [t196512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214681_ok]
  decide +kernel
def t196511 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t196511_ok : checkTreeNode 11 72 13 [1,6,0,0,5,4,0,3,8,2] [12] [] t196511 = true := by
  decide +kernel
def t196510 : CertTree := (.branch false t214678 [(1,t214679),(6,t214680)])
theorem t196510_ok : checkTreeNode 11 72 13 [1,0,7,5,10,4,0,3,6,2] [] [] t196510 = true := by
  dsimp only [t196510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214678_ok,t214679_ok,t214680_ok]
  decide +kernel
def t196509 : CertTree := (.conflictDup 1 4 6 10)
theorem t196509_ok : checkTreeNode 11 72 13 [1,7,11,5,0,4,6,3,12,2] [] [] t196509 = true := by
  decide +kernel
def t196508 : CertTree := (.conflictDup 2 4 4 6)
theorem t196508_ok : checkTreeNode 11 72 13 [1,7,11,5,12,4,6,3,0,2] [] [] t196508 = true := by
  decide +kernel
def t196507 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t196507_ok : checkTreeNode 11 72 13 [1,7,11,5,0,4,6,3,0,2] [12] [] t196507 = true := by
  decide +kernel
def t196506 : CertTree := (.conflictDup 1 3 6 8)
theorem t196506_ok : checkTreeNode 11 72 13 [1,6,9,5,0,4,12,3,8,2] [] [] t196506 = true := by
  decide +kernel
def t196505 : CertTree := (.conflictDup 0 3 4 6)
theorem t196505_ok : checkTreeNode 11 72 13 [1,6,9,5,12,4,0,3,8,2] [] [] t196505 = true := by
  decide +kernel
def t196504 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t196504_ok : checkTreeNode 11 72 13 [1,6,9,5,0,4,0,3,8,2] [12] [] t196504 = true := by
  decide +kernel
def t168102 : CertTree := (.conflictDup 3 6 6 9)
theorem t168102_ok : checkTreeNode 11 72 12 [1,0,0,6,9,4,11,3,5,2] [] [] t168102 = true := by
  decide +kernel
def t168101 : CertTree := (.branch false t196535 [(1,t196536),(6,t196537)])
theorem t168101_ok : checkTreeNode 11 72 12 [1,0,11,6,9,4,0,3,5,2] [] [] t168101 = true := by
  dsimp only [t168101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196535_ok,t196536_ok,t196537_ok]
  decide +kernel
def t168100 : CertTree := (.advance 0 2 t196534)
theorem t168100_ok : checkTreeNode 11 72 12 [1,11,0,6,9,4,0,3,5,2] [] [] t168100 = true := by
  dsimp only [t168100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196534_ok]
  decide +kernel
def t168099 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t168099_ok : checkTreeNode 11 72 12 [1,0,0,6,9,4,0,3,5,2] [11] [] t168099 = true := by
  decide +kernel
def t168098 : CertTree := (.conflictDup 2 4 5 7)
theorem t168098_ok : checkTreeNode 11 72 12 [1,0,9,6,0,4,11,3,5,2] [] [] t168098 = true := by
  decide +kernel
def t168097 : CertTree := (.conflictDup 2 4 4 6)
theorem t168097_ok : checkTreeNode 11 72 12 [1,0,9,6,11,4,0,3,5,2] [] [] t168097 = true := by
  decide +kernel
def t168096 : CertTree := (.advance 0 2 t196533)
theorem t168096_ok : checkTreeNode 11 72 12 [1,11,9,6,0,4,0,3,5,2] [] [] t168096 = true := by
  dsimp only [t168096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196533_ok]
  decide +kernel
def t168095 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t168095_ok : checkTreeNode 11 72 12 [1,0,9,6,0,4,0,3,5,2] [11] [] t168095 = true := by
  decide +kernel
def t168094 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t168094_ok : checkTreeNode 11 72 12 [1,0,6,0,9,4,11,3,5,2] [] [] t168094 = true := by
  decide +kernel
def t168093 : CertTree := (.branch false t196530 [(1,t196531),(6,t196532)])
theorem t168093_ok : checkTreeNode 11 72 12 [1,0,6,11,9,4,0,3,5,2] [] [] t168093 = true := by
  dsimp only [t168093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196530_ok,t196531_ok,t196532_ok]
  decide +kernel
def t168092 : CertTree := (.advance 0 2 t196529)
theorem t168092_ok : checkTreeNode 11 72 12 [1,11,6,0,9,4,0,3,5,2] [] [] t168092 = true := by
  dsimp only [t168092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196529_ok]
  decide +kernel
def t168091 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t168091_ok : checkTreeNode 11 72 12 [1,0,6,0,9,4,0,3,5,2] [11] [] t168091 = true := by
  decide +kernel
def t168090 : CertTree := (.conflictDup 2 4 5 7)
theorem t168090_ok : checkTreeNode 11 72 12 [1,0,6,9,0,4,11,3,5,2] [] [] t168090 = true := by
  decide +kernel
def t168089 : CertTree := (.conflictDup 2 4 4 6)
theorem t168089_ok : checkTreeNode 11 72 12 [1,0,6,9,11,4,0,3,5,2] [] [] t168089 = true := by
  decide +kernel
def t168088 : CertTree := (.advance 0 2 t196528)
theorem t168088_ok : checkTreeNode 11 72 12 [1,11,6,9,0,4,0,3,5,2] [] [] t168088 = true := by
  dsimp only [t168088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196528_ok]
  decide +kernel
def t168087 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t168087_ok : checkTreeNode 11 72 12 [1,0,6,9,0,4,0,3,5,2] [11] [] t168087 = true := by
  decide +kernel
def t168086 : CertTree := (.advance 5 8 t196527)
theorem t168086_ok : checkTreeNode 11 72 12 [1,10,6,7,0,4,5,3,0,2] [] [] t168086 = true := by
  dsimp only [t168086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196527_ok]
  decide +kernel
def t168085 : CertTree := (.conflictDup 4 6 7 9)
theorem t168085_ok : checkTreeNode 11 72 12 [1,6,0,0,10,4,5,3,11,2] [] [] t168085 = true := by
  decide +kernel
def t168084 : CertTree := (.advance 5 8 t196526)
theorem t168084_ok : checkTreeNode 11 72 12 [1,6,0,11,10,4,5,3,0,2] [] [] t168084 = true := by
  dsimp only [t168084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196526_ok]
  decide +kernel
def t168083 : CertTree := (.advance 5 8 t196525)
theorem t168083_ok : checkTreeNode 11 72 12 [1,6,11,0,10,4,5,3,0,2] [] [] t168083 = true := by
  dsimp only [t168083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196525_ok]
  decide +kernel
def t168082 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t168082_ok : checkTreeNode 11 72 12 [1,6,0,0,10,4,5,3,0,2] [11] [] t168082 = true := by
  decide +kernel
def t168081 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t168081_ok : checkTreeNode 11 72 12 [1,6,0,10,0,4,5,3,11,2] [] [] t168081 = true := by
  decide +kernel
def t168080 : CertTree := (.advance 5 8 t196524)
theorem t168080_ok : checkTreeNode 11 72 12 [1,6,0,10,11,4,5,3,0,2] [] [] t168080 = true := by
  dsimp only [t168080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196524_ok]
  decide +kernel
def t168079 : CertTree := (.advance 5 8 t196523)
theorem t168079_ok : checkTreeNode 11 72 12 [1,6,11,10,0,4,5,3,0,2] [] [] t168079 = true := by
  dsimp only [t168079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196523_ok]
  decide +kernel
def t168078 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t168078_ok : checkTreeNode 11 72 12 [1,6,0,10,0,4,5,3,0,2] [11] [] t168078 = true := by
  decide +kernel
def t168077 : CertTree := (.conflictDup 1 3 7 10)
theorem t168077_ok : checkTreeNode 11 72 12 [1,6,10,0,0,4,5,3,11,2] [] [] t168077 = true := by
  decide +kernel
def t168076 : CertTree := (.advance 5 8 t196522)
theorem t168076_ok : checkTreeNode 11 72 12 [1,6,10,0,11,4,5,3,0,2] [] [] t168076 = true := by
  dsimp only [t168076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196522_ok]
  decide +kernel
def t168075 : CertTree := (.advance 5 8 t196521)
theorem t168075_ok : checkTreeNode 11 72 12 [1,6,10,11,0,4,5,3,0,2] [] [] t168075 = true := by
  dsimp only [t168075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196521_ok]
  decide +kernel
def t168074 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t168074_ok : checkTreeNode 11 72 12 [1,6,10,0,0,4,5,3,0,2] [11] [] t168074 = true := by
  decide +kernel
def t168073 : CertTree := (.branch false t196518 [(2,t196519),(8,t196520)])
theorem t168073_ok : checkTreeNode 11 72 12 [1,7,0,6,5,4,10,3,0,2] [] [] t168073 = true := by
  dsimp only [t168073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196518_ok,t196519_ok,t196520_ok]
  decide +kernel
def t168072 : CertTree := (.branch false t196515 [(6,t196516),(8,t196517)])
theorem t168072_ok : checkTreeNode 11 72 12 [1,7,10,6,5,4,0,3,0,2] [] [] t168072 = true := by
  dsimp only [t168072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196515_ok,t196516_ok,t196517_ok]
  decide +kernel
def t168071 : CertTree := (.conflictDup 1 3 8 10)
theorem t168071_ok : checkTreeNode 11 72 12 [1,7,6,10,5,4,0,3,11,2] [] [] t168071 = true := by
  decide +kernel
def t168070 : CertTree := (.conflictDup 0 3 6 8)
theorem t168070_ok : checkTreeNode 11 72 12 [1,7,6,10,5,4,11,3,0,2] [] [] t168070 = true := by
  decide +kernel
def t168069 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t168069_ok : checkTreeNode 11 72 12 [1,7,6,10,5,4,0,3,0,2] [11] [] t168069 = true := by
  decide +kernel
def t168068 : CertTree := (.branch false t196511 [(2,t196512),(3,t196513),(6,t196514)])
theorem t168068_ok : checkTreeNode 11 72 12 [1,6,0,0,5,4,0,3,8,2] [] [] t168068 = true := by
  dsimp only [t168068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196511_ok,t196512_ok,t196513_ok,t196514_ok]
  decide +kernel
def t168067 : CertTree := (.advance 2 4 t196510)
theorem t168067_ok : checkTreeNode 11 72 12 [1,0,7,5,10,4,0,3,6,2] [] [] t168067 = true := by
  dsimp only [t168067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196510_ok]
  decide +kernel
def t168066 : CertTree := (.conflictDup 5 8 8 10)
theorem t168066_ok : checkTreeNode 11 72 12 [1,7,0,5,0,4,6,3,11,2] [] [] t168066 = true := by
  decide +kernel
def t168065 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t168065_ok : checkTreeNode 11 72 12 [1,7,0,5,11,4,6,3,0,2] [] [] t168065 = true := by
  decide +kernel
def t168064 : CertTree := (.branch false t196507 [(4,t196508),(8,t196509)])
theorem t168064_ok : checkTreeNode 11 72 12 [1,7,11,5,0,4,6,3,0,2] [] [] t168064 = true := by
  dsimp only [t168064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196507_ok,t196508_ok,t196509_ok]
  decide +kernel
def t168063 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t168063_ok : checkTreeNode 11 72 12 [1,7,0,5,0,4,6,3,0,2] [11] [] t168063 = true := by
  decide +kernel
def t168062 : CertTree := (.branch false t196504 [(4,t196505),(6,t196506)])
theorem t168062_ok : checkTreeNode 11 72 12 [1,6,9,5,0,4,0,3,8,2] [] [] t168062 = true := by
  dsimp only [t168062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196504_ok,t196505_ok,t196506_ok]
  decide +kernel
def t131554 : CertTree := (.branch false t168099 [(1,t168100),(2,t168101),(6,t168102)])
theorem t131554_ok : checkTreeNode 11 72 11 [1,0,0,6,9,4,0,3,5,2] [] [] t131554 = true := by
  dsimp only [t131554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168099_ok,t168100_ok,t168101_ok,t168102_ok]
  decide +kernel
def t131553 : CertTree := (.branch false t168095 [(1,t168096),(4,t168097),(6,t168098)])
theorem t131553_ok : checkTreeNode 11 72 11 [1,0,9,6,0,4,0,3,5,2] [] [] t131553 = true := by
  dsimp only [t131553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168095_ok,t168096_ok,t168097_ok,t168098_ok]
  decide +kernel
def t131552 : CertTree := (.branch false t168091 [(1,t168092),(3,t168093),(6,t168094)])
theorem t131552_ok : checkTreeNode 11 72 11 [1,0,6,0,9,4,0,3,5,2] [] [] t131552 = true := by
  dsimp only [t131552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168091_ok,t168092_ok,t168093_ok,t168094_ok]
  decide +kernel
def t131551 : CertTree := (.branch false t168087 [(1,t168088),(4,t168089),(6,t168090)])
theorem t131551_ok : checkTreeNode 11 72 11 [1,0,6,9,0,4,0,3,5,2] [] [] t131551 = true := by
  dsimp only [t131551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168087_ok,t168088_ok,t168089_ok,t168090_ok]
  decide +kernel
def t131550 : CertTree := (.conflictDup 5 8 8 10)
theorem t131550_ok : checkTreeNode 11 72 11 [1,0,6,7,0,4,5,3,10,2] [] [] t131550 = true := by
  decide +kernel
def t131549 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t131549_ok : checkTreeNode 11 72 11 [1,0,6,7,10,4,5,3,0,2] [] [] t131549 = true := by
  decide +kernel
def t131548 : CertTree := (.advance 0 2 t168086)
theorem t131548_ok : checkTreeNode 11 72 11 [1,10,6,7,0,4,5,3,0,2] [] [] t131548 = true := by
  dsimp only [t131548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168086_ok]
  decide +kernel
def t131547 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t131547_ok : checkTreeNode 11 72 11 [1,0,6,7,0,4,5,3,0,2] [10] [] t131547 = true := by
  decide +kernel
def t131546 : CertTree := (.conflictDup 5 8 8 10)
theorem t131546_ok : checkTreeNode 11 72 11 [1,6,0,0,0,4,5,3,10,2] [] [] t131546 = true := by
  decide +kernel
def t131545 : CertTree := (.branch false t168082 [(2,t168083),(3,t168084),(8,t168085)])
theorem t131545_ok : checkTreeNode 11 72 11 [1,6,0,0,10,4,5,3,0,2] [] [] t131545 = true := by
  dsimp only [t131545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168082_ok,t168083_ok,t168084_ok,t168085_ok]
  decide +kernel
def t131544 : CertTree := (.branch false t168078 [(2,t168079),(4,t168080),(8,t168081)])
theorem t131544_ok : checkTreeNode 11 72 11 [1,6,0,10,0,4,5,3,0,2] [] [] t131544 = true := by
  dsimp only [t131544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168078_ok,t168079_ok,t168080_ok,t168081_ok]
  decide +kernel
def t131543 : CertTree := (.branch false t168074 [(3,t168075),(4,t168076),(8,t168077)])
theorem t131543_ok : checkTreeNode 11 72 11 [1,6,10,0,0,4,5,3,0,2] [] [] t131543 = true := by
  dsimp only [t131543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168074_ok,t168075_ok,t168076_ok,t168077_ok]
  decide +kernel
def t131542 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t131542_ok : checkTreeNode 11 72 11 [1,6,0,0,0,4,5,3,0,2] [10] [] t131542 = true := by
  decide +kernel
def t131541 : CertTree := (.conflictDup 3 6 7 10)
theorem t131541_ok : checkTreeNode 11 72 11 [1,7,0,6,5,4,0,3,10,2] [] [] t131541 = true := by
  decide +kernel
def t131540 : CertTree := (.advance 3 5 t168073)
theorem t131540_ok : checkTreeNode 11 72 11 [1,7,0,6,5,4,10,3,0,2] [] [] t131540 = true := by
  dsimp only [t131540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168073_ok]
  decide +kernel
def t131539 : CertTree := (.advance 3 5 t168072)
theorem t131539_ok : checkTreeNode 11 72 11 [1,7,10,6,5,4,0,3,0,2] [] [] t131539 = true := by
  dsimp only [t131539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168072_ok]
  decide +kernel
def t131538 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839441c834518828c2),(1429,p 0xa94940839c20c6)] [])
theorem t131538_ok : checkTreeNode 11 72 11 [1,7,0,6,5,4,0,3,0,2] [10] [] t131538 = true := by
  decide +kernel
def t131537 : CertTree := (.conflictDup 1 3 7 9)
theorem t131537_ok : checkTreeNode 11 72 11 [1,7,6,0,5,4,0,3,10,2] [] [] t131537 = true := by
  decide +kernel
def t131536 : CertTree := (.conflictDup 1 3 6 8)
theorem t131536_ok : checkTreeNode 11 72 11 [1,7,6,0,5,4,10,3,0,2] [] [] t131536 = true := by
  decide +kernel
def t131535 : CertTree := (.branch false t168069 [(6,t168070),(8,t168071)])
theorem t131535_ok : checkTreeNode 11 72 11 [1,7,6,10,5,4,0,3,0,2] [] [] t131535 = true := by
  dsimp only [t131535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168069_ok,t168070_ok,t168071_ok]
  decide +kernel
def t131534 : CertTree := (.dual 10000 [(833,p 0x1529282241cc20e51a2106),(1667,p 0xa9494111ce61a2106)] [])
theorem t131534_ok : checkTreeNode 11 72 11 [1,7,6,0,5,4,0,3,0,2] [10] [] t131534 = true := by
  decide +kernel
def t131533 : CertTree := (.advance 7 9 t168068)
theorem t131533_ok : checkTreeNode 11 72 11 [1,6,0,0,5,4,0,3,8,2] [] [] t131533 = true := by
  dsimp only [t131533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168068_ok]
  decide +kernel
def t131532 : CertTree := (.conflictDup 5 7 8 10)
theorem t131532_ok : checkTreeNode 11 72 11 [1,6,0,0,5,4,8,3,10,2] [] [] t131532 = true := by
  decide +kernel
def t131531 : CertTree := (.conflictDup 3 5 5 8)
theorem t131531_ok : checkTreeNode 11 72 11 [1,6,0,10,5,4,8,3,0,2] [] [] t131531 = true := by
  decide +kernel
def t131530 : CertTree := (.conflictDup 0 3 4 7)
theorem t131530_ok : checkTreeNode 11 72 11 [1,6,10,0,5,4,8,3,0,2] [] [] t131530 = true := by
  decide +kernel
def t131529 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131529_ok : checkTreeNode 11 72 11 [1,6,0,0,5,4,8,3,0,2] [10] [] t131529 = true := by
  decide +kernel
def t131528 : CertTree := (.conflictDup 3 5 7 9)
theorem t131528_ok : checkTreeNode 11 72 11 [1,6,0,8,5,4,0,3,10,2] [] [] t131528 = true := by
  decide +kernel
def t131527 : CertTree := (.conflictDup 3 5 6 8)
theorem t131527_ok : checkTreeNode 11 72 11 [1,6,0,8,5,4,10,3,0,2] [] [] t131527 = true := by
  decide +kernel
def t131526 : CertTree := (.conflictDup 0 3 3 6)
theorem t131526_ok : checkTreeNode 11 72 11 [1,6,10,8,5,4,0,3,0,2] [] [] t131526 = true := by
  decide +kernel
def t131525 : CertTree := (.dual 10006 [(556,p 0x54a4a0a94730a39441c834618830c2),(1111,p 0x1529281e39cc1c318818c2)] [])
theorem t131525_ok : checkTreeNode 11 72 11 [1,6,0,8,5,4,0,3,0,2] [10] [] t131525 = true := by
  decide +kernel
def t131524 : CertTree := (.conflictDup 0 3 7 10)
theorem t131524_ok : checkTreeNode 11 72 11 [1,6,8,0,5,4,0,3,10,2] [] [] t131524 = true := by
  decide +kernel
def t131523 : CertTree := (.conflictDup 1 3 5 7)
theorem t131523_ok : checkTreeNode 11 72 11 [1,6,8,0,5,4,10,3,0,2] [] [] t131523 = true := by
  decide +kernel
def t131522 : CertTree := (.conflictDup 0 3 3 5)
theorem t131522_ok : checkTreeNode 11 72 11 [1,6,8,10,5,4,0,3,0,2] [] [] t131522 = true := by
  decide +kernel
def t131521 : CertTree := (.dual 10000 [(833,p 0x1529282241cc20e51a2106),(1667,p 0xa9494111ce61a2106)] [])
theorem t131521_ok : checkTreeNode 11 72 11 [1,6,8,0,5,4,0,3,0,2] [10] [] t131521 = true := by
  decide +kernel
def t131520 : CertTree := (.dual 8 [(1,p 0x1e314814a3122082),(1,p 0x18a50a1082)] [])
theorem t131520_ok : checkTreeNode 11 72 11 [1,0,7,5,0,4,10,3,6,2] [] [] t131520 = true := by
  decide +kernel
def t131519 : CertTree := (.advance 7 10 t168067)
theorem t131519_ok : checkTreeNode 11 72 11 [1,0,7,5,10,4,0,3,6,2] [] [] t131519 = true := by
  dsimp only [t131519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168067_ok]
  decide +kernel
def t131518 : CertTree := (.conflictDup 0 2 7 10)
theorem t131518_ok : checkTreeNode 11 72 11 [1,10,7,5,0,4,0,3,6,2] [] [] t131518 = true := by
  decide +kernel
def t131517 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t131517_ok : checkTreeNode 11 72 11 [1,0,7,5,0,4,0,3,6,2] [10] [] t131517 = true := by
  decide +kernel
def t131516 : CertTree := (.branch false t168063 [(2,t168064),(4,t168065),(8,t168066)])
theorem t131516_ok : checkTreeNode 11 72 11 [1,7,0,5,0,4,6,3,0,2] [] [] t131516 = true := by
  dsimp only [t131516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168063_ok,t168064_ok,t168065_ok,t168066_ok]
  decide +kernel
def t131515 : CertTree := (.advance 7 9 t168062)
theorem t131515_ok : checkTreeNode 11 72 11 [1,6,9,5,0,4,0,3,8,2] [] [] t131515 = true := by
  dsimp only [t131515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168062_ok]
  decide +kernel
def t131514 : CertTree := (.conflictDup 5 7 8 10)
theorem t131514_ok : checkTreeNode 11 72 11 [1,6,0,5,9,4,8,3,10,2] [] [] t131514 = true := by
  decide +kernel
def t131513 : CertTree := (.conflictDup 2 4 5 8)
theorem t131513_ok : checkTreeNode 11 72 11 [1,6,10,5,9,4,8,3,0,2] [] [] t131513 = true := by
  decide +kernel
def t131512 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131512_ok : checkTreeNode 11 72 11 [1,6,0,5,9,4,8,3,0,2] [10] [] t131512 = true := by
  decide +kernel
def t91950 : CertTree := (.dual 13 [(1,p 0x4472905922082),(1,p 0x3c62904922082)] [])
theorem t91950_ok : checkTreeNode 11 72 10 [1,0,0,6,0,4,9,3,5,2] [] [] t91950 = true := by
  decide +kernel
def t91949 : CertTree := (.advance 7 10 t131554)
theorem t91949_ok : checkTreeNode 11 72 10 [1,0,0,6,9,4,0,3,5,2] [] [] t91949 = true := by
  dsimp only [t91949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131554_ok]
  decide +kernel
def t91948 : CertTree := (.advance 7 10 t131553)
theorem t91948_ok : checkTreeNode 11 72 10 [1,0,9,6,0,4,0,3,5,2] [] [] t91948 = true := by
  dsimp only [t91948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131553_ok]
  decide +kernel
def t91947 : CertTree := (.conflictDup 0 2 7 10)
theorem t91947_ok : checkTreeNode 11 72 10 [1,9,0,6,0,4,0,3,5,2] [] [] t91947 = true := by
  decide +kernel
def t91946 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t91946_ok : checkTreeNode 11 72 10 [1,0,0,6,0,4,0,3,5,2] [9] [] t91946 = true := by
  decide +kernel
def t91945 : CertTree := (.dual 8 [(1,p 0x44b10830e1882),(1,p 0x3c910830e1882)] [])
theorem t91945_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,9,3,5,2] [] [] t91945 = true := by
  decide +kernel
def t91944 : CertTree := (.advance 7 10 t131552)
theorem t91944_ok : checkTreeNode 11 72 10 [1,0,6,0,9,4,0,3,5,2] [] [] t91944 = true := by
  dsimp only [t91944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131552_ok]
  decide +kernel
def t91943 : CertTree := (.advance 7 10 t131551)
theorem t91943_ok : checkTreeNode 11 72 10 [1,0,6,9,0,4,0,3,5,2] [] [] t91943 = true := by
  dsimp only [t91943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131551_ok]
  decide +kernel
def t91942 : CertTree := (.conflictDup 0 2 7 10)
theorem t91942_ok : checkTreeNode 11 72 10 [1,9,6,0,0,4,0,3,5,2] [] [] t91942 = true := by
  decide +kernel
def t91941 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t91941_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,0,3,5,2] [9] [] t91941 = true := by
  decide +kernel
def t91940 : CertTree := (.branch false t131547 [(1,t131548),(4,t131549),(8,t131550)])
theorem t91940_ok : checkTreeNode 11 72 10 [1,0,6,7,0,4,5,3,0,2] [] [] t91940 = true := by
  dsimp only [t91940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131547_ok,t131548_ok,t131549_ok,t131550_ok]
  decide +kernel
def t91939 : CertTree := (.branch false t131542 [(2,t131543),(3,t131544),(4,t131545),(8,t131546)])
theorem t91939_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,5,3,0,2] [] [] t91939 = true := by
  dsimp only [t91939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131542_ok,t131543_ok,t131544_ok,t131545_ok,t131546_ok]
  decide +kernel
def t91938 : CertTree := (.branch false t131538 [(2,t131539),(6,t131540),(8,t131541)])
theorem t91938_ok : checkTreeNode 11 72 10 [1,7,0,6,5,4,0,3,0,2] [] [] t91938 = true := by
  dsimp only [t91938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131538_ok,t131539_ok,t131540_ok,t131541_ok]
  decide +kernel
def t91937 : CertTree := (.branch false t131534 [(3,t131535),(6,t131536),(8,t131537)])
theorem t91937_ok : checkTreeNode 11 72 10 [1,7,6,0,5,4,0,3,0,2] [] [] t91937 = true := by
  dsimp only [t91937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131534_ok,t131535_ok,t131536_ok,t131537_ok]
  decide +kernel
def t91936 : CertTree := (.advance 8 10 t131533)
theorem t91936_ok : checkTreeNode 11 72 10 [1,6,0,0,5,4,0,3,8,2] [] [] t91936 = true := by
  dsimp only [t91936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131533_ok]
  decide +kernel
def t91935 : CertTree := (.branch false t131529 [(2,t131530),(3,t131531),(8,t131532)])
theorem t91935_ok : checkTreeNode 11 72 10 [1,6,0,0,5,4,8,3,0,2] [] [] t91935 = true := by
  dsimp only [t91935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131529_ok,t131530_ok,t131531_ok,t131532_ok]
  decide +kernel
def t91934 : CertTree := (.branch false t131525 [(2,t131526),(6,t131527),(8,t131528)])
theorem t91934_ok : checkTreeNode 11 72 10 [1,6,0,8,5,4,0,3,0,2] [] [] t91934 = true := by
  dsimp only [t91934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131525_ok,t131526_ok,t131527_ok,t131528_ok]
  decide +kernel
def t91933 : CertTree := (.branch false t131521 [(3,t131522),(6,t131523),(8,t131524)])
theorem t91933_ok : checkTreeNode 11 72 10 [1,6,8,0,5,4,0,3,0,2] [] [] t91933 = true := by
  dsimp only [t91933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131521_ok,t131522_ok,t131523_ok,t131524_ok]
  decide +kernel
def t91932 : CertTree := (.branch false t131517 [(1,t131518),(4,t131519),(6,t131520)])
theorem t91932_ok : checkTreeNode 11 72 10 [1,0,7,5,0,4,0,3,6,2] [] [] t91932 = true := by
  dsimp only [t91932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131517_ok,t131518_ok,t131519_ok,t131520_ok]
  decide +kernel
def t91931 : CertTree := (.advance 5 7 t131516)
theorem t91931_ok : checkTreeNode 11 72 10 [1,7,0,5,0,4,6,3,0,2] [] [] t91931 = true := by
  dsimp only [t91931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131516_ok]
  decide +kernel
def t91930 : CertTree := (.conflictDup 3 5 8 10)
theorem t91930_ok : checkTreeNode 11 72 10 [1,7,0,5,6,4,0,3,9,2] [] [] t91930 = true := by
  decide +kernel
def t91929 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c34518828c2),(833,p 0xa94940a49c524c2c418820c2)] [])
theorem t91929_ok : checkTreeNode 11 72 10 [1,7,0,5,6,4,9,3,0,2] [] [] t91929 = true := by
  decide +kernel
def t91928 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839439c8),(264,p 0x1529282239cc),(1052,p 0x54a4a041ce)] [])
theorem t91928_ok : checkTreeNode 11 72 10 [1,7,9,5,6,4,0,3,0,2] [] [] t91928 = true := by
  decide +kernel
def t91927 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t91927_ok : checkTreeNode 11 72 10 [1,7,0,5,6,4,0,3,0,2] [9] [] t91927 = true := by
  decide +kernel
def t91926 : CertTree := (.conflictDup 2 4 8 10)
theorem t91926_ok : checkTreeNode 11 72 10 [1,7,6,5,0,4,0,3,9,2] [] [] t91926 = true := by
  decide +kernel
def t91925 : CertTree := (.conflictDup 1 3 5 7)
theorem t91925_ok : checkTreeNode 11 72 10 [1,7,6,5,0,4,9,3,0,2] [] [] t91925 = true := by
  decide +kernel
def t91924 : CertTree := (.conflictDup 1 3 4 6)
theorem t91924_ok : checkTreeNode 11 72 10 [1,7,6,5,9,4,0,3,0,2] [] [] t91924 = true := by
  decide +kernel
def t91923 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91923_ok : checkTreeNode 11 72 10 [1,7,6,5,0,4,0,3,0,2] [9] [] t91923 = true := by
  decide +kernel
def t91922 : CertTree := (.conflictDup 5 7 7 10)
theorem t91922_ok : checkTreeNode 11 72 10 [1,6,0,5,0,4,9,3,8,2] [] [] t91922 = true := by
  decide +kernel
def t91921 : CertTree := (.conflictDup 4 6 7 10)
theorem t91921_ok : checkTreeNode 11 72 10 [1,6,0,5,9,4,0,3,8,2] [] [] t91921 = true := by
  decide +kernel
def t91920 : CertTree := (.advance 8 10 t131515)
theorem t91920_ok : checkTreeNode 11 72 10 [1,6,9,5,0,4,0,3,8,2] [] [] t91920 = true := by
  dsimp only [t91920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131515_ok]
  decide +kernel
def t91919 : CertTree := (.dual 16 [(1,p 0x1520e61a314824418820c2),(1,p 0x1120e61a314824418820c2),(2,p 0x2239cc34629020c6)] [])
theorem t91919_ok : checkTreeNode 11 72 10 [1,6,0,5,0,4,0,3,8,2] [9] [] t91919 = true := by
  decide +kernel
def t91918 : CertTree := (.conflictDup 6 8 8 10)
theorem t91918_ok : checkTreeNode 11 72 10 [1,6,0,5,0,4,8,3,9,2] [] [] t91918 = true := by
  decide +kernel
def t91917 : CertTree := (.branch false t131512 [(2,t131513),(8,t131514)])
theorem t91917_ok : checkTreeNode 11 72 10 [1,6,0,5,9,4,8,3,0,2] [] [] t91917 = true := by
  dsimp only [t91917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131512_ok,t131513_ok,t131514_ok]
  decide +kernel
def t91916 : CertTree := (.conflictDup 1 3 5 8)
theorem t91916_ok : checkTreeNode 11 72 10 [1,6,9,5,0,4,8,3,0,2] [] [] t91916 = true := by
  decide +kernel
def t91915 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91915_ok : checkTreeNode 11 72 10 [1,6,0,5,0,4,8,3,0,2] [9] [] t91915 = true := by
  decide +kernel
def t91914 : CertTree := (.conflictDup 4 6 7 9)
theorem t91914_ok : checkTreeNode 11 72 10 [1,6,0,5,8,4,0,3,9,2] [] [] t91914 = true := by
  decide +kernel
def t91913 : CertTree := (.conflictDup 4 6 6 8)
theorem t91913_ok : checkTreeNode 11 72 10 [1,6,0,5,8,4,9,3,0,2] [] [] t91913 = true := by
  decide +kernel
def t91912 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t91912_ok : checkTreeNode 11 72 10 [1,6,9,5,8,4,0,3,0,2] [] [] t91912 = true := by
  decide +kernel
def t91911 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t91911_ok : checkTreeNode 11 72 10 [1,6,0,5,8,4,0,3,0,2] [9] [] t91911 = true := by
  decide +kernel
def t91910 : CertTree := (.conflictDup 1 3 7 10)
theorem t91910_ok : checkTreeNode 11 72 10 [1,6,8,5,0,4,0,3,9,2] [] [] t91910 = true := by
  decide +kernel
def t91909 : CertTree := (.conflictDup 2 4 5 7)
theorem t91909_ok : checkTreeNode 11 72 10 [1,6,8,5,0,4,9,3,0,2] [] [] t91909 = true := by
  decide +kernel
def t91908 : CertTree := (.conflictDup 2 4 4 6)
theorem t91908_ok : checkTreeNode 11 72 10 [1,6,8,5,9,4,0,3,0,2] [] [] t91908 = true := by
  decide +kernel
def t91907 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91907_ok : checkTreeNode 11 72 10 [1,6,8,5,0,4,0,3,0,2] [9] [] t91907 = true := by
  decide +kernel
def t55652 : CertTree := (.branch false t91946 [(1,t91947),(2,t91948),(4,t91949),(6,t91950)])
theorem t55652_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,0,3,5,2] [] [] t55652 = true := by
  dsimp only [t55652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91946_ok,t91947_ok,t91948_ok,t91949_ok,t91950_ok]
  decide +kernel
def t55651 : CertTree := (.branch false t91941 [(1,t91942),(3,t91943),(4,t91944),(6,t91945)])
theorem t55651_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,0,3,5,2] [] [] t55651 = true := by
  dsimp only [t55651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91941_ok,t91942_ok,t91943_ok,t91944_ok,t91945_ok]
  decide +kernel
def t55650 : CertTree := (.advance 5 7 t91940)
theorem t55650_ok : checkTreeNode 11 72 9 [1,0,6,7,0,4,5,3,0,2] [] [] t55650 = true := by
  dsimp only [t55650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91940_ok]
  decide +kernel
def t55649 : CertTree := (.advance 5 7 t91939)
theorem t55649_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,5,3,0,2] [] [] t55649 = true := by
  dsimp only [t55649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91939_ok]
  decide +kernel
def t55648 : CertTree := (.conflictDup 2 4 7 10)
theorem t55648_ok : checkTreeNode 11 72 9 [1,0,7,6,5,4,0,3,8,2] [] [] t55648 = true := by
  decide +kernel
def t55647 : CertTree := (.conflictDup 3 5 6 8)
theorem t55647_ok : checkTreeNode 11 72 9 [1,0,7,6,5,4,8,3,0,2] [] [] t55647 = true := by
  decide +kernel
def t55646 : CertTree := (.conflictDup 0 2 4 6)
theorem t55646_ok : checkTreeNode 11 72 9 [1,8,7,6,5,4,0,3,0,2] [] [] t55646 = true := by
  decide +kernel
def t55645 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55645_ok : checkTreeNode 11 72 9 [1,0,7,6,5,4,0,3,0,2] [8] [] t55645 = true := by
  decide +kernel
def t55644 : CertTree := (.advance 4 6 t91938)
theorem t55644_ok : checkTreeNode 11 72 9 [1,7,0,6,5,4,0,3,0,2] [] [] t55644 = true := by
  dsimp only [t55644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91938_ok]
  decide +kernel
def t55643 : CertTree := (.conflictDup 2 4 7 10)
theorem t55643_ok : checkTreeNode 11 72 9 [1,0,6,7,5,4,0,3,8,2] [] [] t55643 = true := by
  decide +kernel
def t55642 : CertTree := (.conflictDup 3 5 5 7)
theorem t55642_ok : checkTreeNode 11 72 9 [1,0,6,7,5,4,8,3,0,2] [] [] t55642 = true := by
  decide +kernel
def t55641 : CertTree := (.conflictDup 0 2 4 6)
theorem t55641_ok : checkTreeNode 11 72 9 [1,8,6,7,5,4,0,3,0,2] [] [] t55641 = true := by
  decide +kernel
def t55640 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55640_ok : checkTreeNode 11 72 9 [1,0,6,7,5,4,0,3,0,2] [8] [] t55640 = true := by
  decide +kernel
def t55639 : CertTree := (.advance 4 6 t91937)
theorem t55639_ok : checkTreeNode 11 72 9 [1,7,6,0,5,4,0,3,0,2] [] [] t55639 = true := by
  dsimp only [t55639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91937_ok]
  decide +kernel
def t55638 : CertTree := (.advance 4 6 t91936)
theorem t55638_ok : checkTreeNode 11 72 9 [1,6,0,0,5,4,0,3,8,2] [] [] t55638 = true := by
  dsimp only [t55638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91936_ok]
  decide +kernel
def t55637 : CertTree := (.advance 4 6 t91935)
theorem t55637_ok : checkTreeNode 11 72 9 [1,6,0,0,5,4,8,3,0,2] [] [] t55637 = true := by
  dsimp only [t55637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91935_ok]
  decide +kernel
def t55636 : CertTree := (.advance 4 6 t91934)
theorem t55636_ok : checkTreeNode 11 72 9 [1,6,0,8,5,4,0,3,0,2] [] [] t55636 = true := by
  dsimp only [t55636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91934_ok]
  decide +kernel
def t55635 : CertTree := (.advance 4 6 t91933)
theorem t55635_ok : checkTreeNode 11 72 9 [1,6,8,0,5,4,0,3,0,2] [] [] t55635 = true := by
  dsimp only [t55635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91933_ok]
  decide +kernel
def t55634 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d24318818c2)] [])
theorem t55634_ok : checkTreeNode 11 72 9 [1,6,0,0,5,4,0,3,0,2] [8] [] t55634 = true := by
  decide +kernel
def t55633 : CertTree := (.advance 7 9 t91932)
theorem t55633_ok : checkTreeNode 11 72 9 [1,0,7,5,0,4,0,3,6,2] [] [] t55633 = true := by
  dsimp only [t55633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91932_ok]
  decide +kernel
def t55632 : CertTree := (.conflictDup 5 7 8 10)
theorem t55632_ok : checkTreeNode 11 72 9 [1,0,7,5,0,4,6,3,8,2] [] [] t55632 = true := by
  decide +kernel
def t55631 : CertTree := (.conflictDup 3 5 5 8)
theorem t55631_ok : checkTreeNode 11 72 9 [1,0,7,5,8,4,6,3,0,2] [] [] t55631 = true := by
  decide +kernel
def t55630 : CertTree := (.conflictDup 0 2 6 8)
theorem t55630_ok : checkTreeNode 11 72 9 [1,8,7,5,0,4,6,3,0,2] [] [] t55630 = true := by
  decide +kernel
def t55629 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t55629_ok : checkTreeNode 11 72 9 [1,0,7,5,0,4,6,3,0,2] [8] [] t55629 = true := by
  decide +kernel
def t55628 : CertTree := (.advance 6 8 t91931)
theorem t55628_ok : checkTreeNode 11 72 9 [1,7,0,5,0,4,6,3,0,2] [] [] t55628 = true := by
  dsimp only [t55628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91931_ok]
  decide +kernel
def t55627 : CertTree := (.conflictDup 4 6 8 10)
theorem t55627_ok : checkTreeNode 11 72 9 [1,0,7,5,6,4,0,3,8,2] [] [] t55627 = true := by
  decide +kernel
def t55626 : CertTree := (.conflictDup 3 5 6 8)
theorem t55626_ok : checkTreeNode 11 72 9 [1,0,7,5,6,4,8,3,0,2] [] [] t55626 = true := by
  decide +kernel
def t55625 : CertTree := (.conflictDup 1 3 3 6)
theorem t55625_ok : checkTreeNode 11 72 9 [1,8,7,5,6,4,0,3,0,2] [] [] t55625 = true := by
  decide +kernel
def t55624 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55624_ok : checkTreeNode 11 72 9 [1,0,7,5,6,4,0,3,0,2] [8] [] t55624 = true := by
  decide +kernel
def t55623 : CertTree := (.branch false t91927 [(2,t91928),(6,t91929),(8,t91930)])
theorem t55623_ok : checkTreeNode 11 72 9 [1,7,0,5,6,4,0,3,0,2] [] [] t55623 = true := by
  dsimp only [t55623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91927_ok,t91928_ok,t91929_ok,t91930_ok]
  decide +kernel
def t55622 : CertTree := (.conflictDup 5 7 7 10)
theorem t55622_ok : checkTreeNode 11 72 9 [1,0,6,5,0,4,8,3,7,2] [] [] t55622 = true := by
  decide +kernel
def t55621 : CertTree := (.conflictDup 4 6 7 10)
theorem t55621_ok : checkTreeNode 11 72 9 [1,0,6,5,8,4,0,3,7,2] [] [] t55621 = true := by
  decide +kernel
def t55620 : CertTree := (.conflictDup 0 2 8 10)
theorem t55620_ok : checkTreeNode 11 72 9 [1,8,6,5,0,4,0,3,7,2] [] [] t55620 = true := by
  decide +kernel
def t55619 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55619_ok : checkTreeNode 11 72 9 [1,0,6,5,0,4,0,3,7,2] [8] [] t55619 = true := by
  decide +kernel
def t55618 : CertTree := (.branch false t91923 [(4,t91924),(6,t91925),(8,t91926)])
theorem t55618_ok : checkTreeNode 11 72 9 [1,7,6,5,0,4,0,3,0,2] [] [] t55618 = true := by
  dsimp only [t55618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91923_ok,t91924_ok,t91925_ok,t91926_ok]
  decide +kernel
def t55617 : CertTree := (.branch false t91919 [(2,t91920),(4,t91921),(6,t91922)])
theorem t55617_ok : checkTreeNode 11 72 9 [1,6,0,5,0,4,0,3,8,2] [] [] t55617 = true := by
  dsimp only [t55617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91919_ok,t91920_ok,t91921_ok,t91922_ok]
  decide +kernel
def t55616 : CertTree := (.branch false t91915 [(2,t91916),(4,t91917),(8,t91918)])
theorem t55616_ok : checkTreeNode 11 72 9 [1,6,0,5,0,4,8,3,0,2] [] [] t55616 = true := by
  dsimp only [t55616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91915_ok,t91916_ok,t91917_ok,t91918_ok]
  decide +kernel
def t55615 : CertTree := (.branch false t91911 [(2,t91912),(6,t91913),(8,t91914)])
theorem t55615_ok : checkTreeNode 11 72 9 [1,6,0,5,8,4,0,3,0,2] [] [] t55615 = true := by
  dsimp only [t55615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91911_ok,t91912_ok,t91913_ok,t91914_ok]
  decide +kernel
def t55614 : CertTree := (.branch false t91907 [(4,t91908),(6,t91909),(8,t91910)])
theorem t55614_ok : checkTreeNode 11 72 9 [1,6,8,5,0,4,0,3,0,2] [] [] t55614 = true := by
  dsimp only [t55614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91907_ok,t91908_ok,t91909_ok,t91910_ok]
  decide +kernel
def t55613 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t55613_ok : checkTreeNode 11 72 9 [1,6,0,5,0,4,0,3,0,2] [8] [] t55613 = true := by
  decide +kernel
def t28780 : CertTree := (.advance 7 9 t55652)
theorem t28780_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,3,5,2] [] [] t28780 = true := by
  dsimp only [t28780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55652_ok]
  decide +kernel
def t28779 : CertTree := (.advance 7 9 t55651)
theorem t28779_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,3,5,2] [] [] t28779 = true := by
  dsimp only [t28779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55651_ok]
  decide +kernel
def t28778 : CertTree := (.conflictDup 5 7 8 10)
theorem t28778_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,5,3,7,2] [] [] t28778 = true := by
  decide +kernel
def t28777 : CertTree := (.dual 10000 [(595,p 0x54a4a0524e29261492911c83162882),(476,p 0x15292812938b10830e1882),(834,p 0x525210840e1882)] [])
theorem t28777_ok : checkTreeNode 11 72 8 [1,0,6,0,7,4,5,3,0,2] [] [] t28777 = true := by
  decide +kernel
def t28776 : CertTree := (.advance 6 8 t55650)
theorem t28776_ok : checkTreeNode 11 72 8 [1,0,6,7,0,4,5,3,0,2] [] [] t28776 = true := by
  dsimp only [t28776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55650_ok]
  decide +kernel
def t28775 : CertTree := (.conflictDup 0 2 6 8)
theorem t28775_ok : checkTreeNode 11 72 8 [1,7,6,0,0,4,5,3,0,2] [] [] t28775 = true := by
  decide +kernel
def t28774 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28774_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,5,3,0,2] [7] [] t28774 = true := by
  decide +kernel
def t28773 : CertTree := (.advance 6 8 t55649)
theorem t28773_ok : checkTreeNode 11 72 8 [1,6,0,0,0,4,5,3,0,2] [] [] t28773 = true := by
  dsimp only [t28773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55649_ok]
  decide +kernel
def t28772 : CertTree := (.conflictDup 4 6 8 10)
theorem t28772_ok : checkTreeNode 11 72 8 [1,0,0,6,5,4,0,3,7,2] [] [] t28772 = true := by
  decide +kernel
def t28771 : CertTree := (.conflictDup 3 5 5 7)
theorem t28771_ok : checkTreeNode 11 72 8 [1,0,0,6,5,4,7,3,0,2] [] [] t28771 = true := by
  decide +kernel
def t28770 : CertTree := (.branch false t55645 [(1,t55646),(6,t55647),(8,t55648)])
theorem t28770_ok : checkTreeNode 11 72 8 [1,0,7,6,5,4,0,3,0,2] [] [] t28770 = true := by
  dsimp only [t28770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55645_ok,t55646_ok,t55647_ok,t55648_ok]
  decide +kernel
def t28769 : CertTree := (.advance 0 2 t55644)
theorem t28769_ok : checkTreeNode 11 72 8 [1,7,0,6,5,4,0,3,0,2] [] [] t28769 = true := by
  dsimp only [t28769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55644_ok]
  decide +kernel
def t28768 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28768_ok : checkTreeNode 11 72 8 [1,0,0,6,5,4,0,3,0,2] [7] [] t28768 = true := by
  decide +kernel
def t28767 : CertTree := (.conflictDup 4 6 8 10)
theorem t28767_ok : checkTreeNode 11 72 8 [1,0,6,0,5,4,0,3,7,2] [] [] t28767 = true := by
  decide +kernel
def t28766 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t28766_ok : checkTreeNode 11 72 8 [1,0,6,0,5,4,7,3,0,2] [] [] t28766 = true := by
  decide +kernel
def t28765 : CertTree := (.branch false t55640 [(1,t55641),(6,t55642),(8,t55643)])
theorem t28765_ok : checkTreeNode 11 72 8 [1,0,6,7,5,4,0,3,0,2] [] [] t28765 = true := by
  dsimp only [t28765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55640_ok,t55641_ok,t55642_ok,t55643_ok]
  decide +kernel
def t28764 : CertTree := (.advance 0 2 t55639)
theorem t28764_ok : checkTreeNode 11 72 8 [1,7,6,0,5,4,0,3,0,2] [] [] t28764 = true := by
  dsimp only [t28764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55639_ok]
  decide +kernel
def t28763 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t28763_ok : checkTreeNode 11 72 8 [1,0,6,0,5,4,0,3,0,2] [7] [] t28763 = true := by
  decide +kernel
def t28762 : CertTree := (.branch false t55634 [(2,t55635),(3,t55636),(6,t55637),(8,t55638)])
theorem t28762_ok : checkTreeNode 11 72 8 [1,6,0,0,5,4,0,3,0,2] [] [] t28762 = true := by
  dsimp only [t28762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55634_ok,t55635_ok,t55636_ok,t55637_ok,t55638_ok]
  decide +kernel
def t28761 : CertTree := (.conflictDup 5 7 7 10)
theorem t28761_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,7,3,6,2] [] [] t28761 = true := by
  decide +kernel
def t28760 : CertTree := (.conflictDup 4 6 7 10)
theorem t28760_ok : checkTreeNode 11 72 8 [1,0,0,5,7,4,0,3,6,2] [] [] t28760 = true := by
  decide +kernel
def t28759 : CertTree := (.advance 8 10 t55633)
theorem t28759_ok : checkTreeNode 11 72 8 [1,0,7,5,0,4,0,3,6,2] [] [] t28759 = true := by
  dsimp only [t28759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55633_ok]
  decide +kernel
def t28758 : CertTree := (.conflictDup 0 2 8 10)
theorem t28758_ok : checkTreeNode 11 72 8 [1,7,0,5,0,4,0,3,6,2] [] [] t28758 = true := by
  decide +kernel
def t28757 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t28757_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,0,3,6,2] [7] [] t28757 = true := by
  decide +kernel
def t28756 : CertTree := (.conflictDup 6 8 8 10)
theorem t28756_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,6,3,7,2] [] [] t28756 = true := by
  decide +kernel
def t28755 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t28755_ok : checkTreeNode 11 72 8 [1,0,0,5,7,4,6,3,0,2] [] [] t28755 = true := by
  decide +kernel
def t28754 : CertTree := (.branch false t55629 [(1,t55630),(4,t55631),(8,t55632)])
theorem t28754_ok : checkTreeNode 11 72 8 [1,0,7,5,0,4,6,3,0,2] [] [] t28754 = true := by
  dsimp only [t28754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55629_ok,t55630_ok,t55631_ok,t55632_ok]
  decide +kernel
def t28753 : CertTree := (.advance 0 2 t55628)
theorem t28753_ok : checkTreeNode 11 72 8 [1,7,0,5,0,4,6,3,0,2] [] [] t28753 = true := by
  dsimp only [t28753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55628_ok]
  decide +kernel
def t28752 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t28752_ok : checkTreeNode 11 72 8 [1,0,0,5,0,4,6,3,0,2] [7] [] t28752 = true := by
  decide +kernel
def t28751 : CertTree := (.conflictDup 4 6 7 9)
theorem t28751_ok : checkTreeNode 11 72 8 [1,0,0,5,6,4,0,3,7,2] [] [] t28751 = true := by
  decide +kernel
def t28750 : CertTree := (.conflictDup 4 6 6 8)
theorem t28750_ok : checkTreeNode 11 72 8 [1,0,0,5,6,4,7,3,0,2] [] [] t28750 = true := by
  decide +kernel
def t28749 : CertTree := (.branch false t55624 [(1,t55625),(6,t55626),(8,t55627)])
theorem t28749_ok : checkTreeNode 11 72 8 [1,0,7,5,6,4,0,3,0,2] [] [] t28749 = true := by
  dsimp only [t28749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55624_ok,t55625_ok,t55626_ok,t55627_ok]
  decide +kernel
def t28748 : CertTree := (.advance 0 2 t55623)
theorem t28748_ok : checkTreeNode 11 72 8 [1,7,0,5,6,4,0,3,0,2] [] [] t28748 = true := by
  dsimp only [t28748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55623_ok]
  decide +kernel
def t28747 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t28747_ok : checkTreeNode 11 72 8 [1,0,0,5,6,4,0,3,0,2] [7] [] t28747 = true := by
  decide +kernel
def t28746 : CertTree := (.branch false t55619 [(1,t55620),(4,t55621),(6,t55622)])
theorem t28746_ok : checkTreeNode 11 72 8 [1,0,6,5,0,4,0,3,7,2] [] [] t28746 = true := by
  dsimp only [t28746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55619_ok,t55620_ok,t55621_ok,t55622_ok]
  decide +kernel
def t28745 : CertTree := (.conflictDup 2 4 5 7)
theorem t28745_ok : checkTreeNode 11 72 8 [1,0,6,5,0,4,7,3,0,2] [] [] t28745 = true := by
  decide +kernel
def t28744 : CertTree := (.conflictDup 2 4 4 6)
theorem t28744_ok : checkTreeNode 11 72 8 [1,0,6,5,7,4,0,3,0,2] [] [] t28744 = true := by
  decide +kernel
def t28743 : CertTree := (.advance 0 2 t55618)
theorem t28743_ok : checkTreeNode 11 72 8 [1,7,6,5,0,4,0,3,0,2] [] [] t28743 = true := by
  dsimp only [t28743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55618_ok]
  decide +kernel
def t28742 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28742_ok : checkTreeNode 11 72 8 [1,0,6,5,0,4,0,3,0,2] [7] [] t28742 = true := by
  decide +kernel
def t28741 : CertTree := (.branch false t55613 [(2,t55614),(4,t55615),(6,t55616),(8,t55617)])
theorem t28741_ok : checkTreeNode 11 72 8 [1,6,0,5,0,4,0,3,0,2] [] [] t28741 = true := by
  dsimp only [t28741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55613_ok,t55614_ok,t55615_ok,t55616_ok,t55617_ok]
  decide +kernel
def t12016 : CertTree := (.conflictDup 5 7 7 10)
theorem t12016_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,6,3,5,2] [] [] t12016 = true := by
  decide +kernel
def t12015 : CertTree := (.conflictDup 4 6 7 10)
theorem t12015_ok : checkTreeNode 11 72 7 [1,0,0,0,6,4,0,3,5,2] [] [] t12015 = true := by
  decide +kernel
def t12014 : CertTree := (.advance 8 10 t28780)
theorem t12014_ok : checkTreeNode 11 72 7 [1,0,0,6,0,4,0,3,5,2] [] [] t12014 = true := by
  dsimp only [t12014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28780_ok]
  decide +kernel
def t12013 : CertTree := (.advance 8 10 t28779)
theorem t12013_ok : checkTreeNode 11 72 7 [1,0,6,0,0,4,0,3,5,2] [] [] t12013 = true := by
  dsimp only [t12013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28779_ok]
  decide +kernel
def t12012 : CertTree := (.conflictDup 0 2 8 10)
theorem t12012_ok : checkTreeNode 11 72 7 [1,6,0,0,0,4,0,3,5,2] [] [] t12012 = true := by
  decide +kernel
def t12011 : CertTree := (.dual 10000 [(641,p 0x54a39879e6922082),(256,p 0x3c739869a48e1882),(641,p 0x3c739869648e1882),(513,p 0x3c739869238a1082),(770,p 0x739c59238a1082)] [])
theorem t12011_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,3,5,2] [6] [] t12011 = true := by
  decide +kernel
def t12010 : CertTree := (.conflictDup 6 8 8 10)
theorem t12010_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,5,3,6,2] [] [] t12010 = true := by
  decide +kernel
def t12009 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t12009_ok : checkTreeNode 11 72 7 [1,0,0,0,6,4,5,3,0,2] [] [] t12009 = true := by
  decide +kernel
def t12008 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t12008_ok : checkTreeNode 11 72 7 [1,0,0,6,0,4,5,3,0,2] [] [] t12008 = true := by
  decide +kernel
def t12007 : CertTree := (.branch false t28774 [(1,t28775),(3,t28776),(4,t28777),(8,t28778)])
theorem t12007_ok : checkTreeNode 11 72 7 [1,0,6,0,0,4,5,3,0,2] [] [] t12007 = true := by
  dsimp only [t12007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28774_ok,t28775_ok,t28776_ok,t28777_ok,t28778_ok]
  decide +kernel
def t12006 : CertTree := (.advance 0 2 t28773)
theorem t12006_ok : checkTreeNode 11 72 7 [1,6,0,0,0,4,5,3,0,2] [] [] t12006 = true := by
  dsimp only [t12006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28773_ok]
  decide +kernel
def t12005 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e6962882),(2,p 0xa94940a49c79a5922082),(2,p 0x54a4a069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t12005_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,5,3,0,2] [6] [] t12005 = true := by
  decide +kernel
def t12004 : CertTree := (.conflictDup 4 6 7 9)
theorem t12004_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,0,3,6,2] [] [] t12004 = true := by
  decide +kernel
def t12003 : CertTree := (.conflictDup 4 6 6 8)
theorem t12003_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,6,3,0,2] [] [] t12003 = true := by
  decide +kernel
def t12002 : CertTree := (.branch false t28768 [(1,t28769),(2,t28770),(6,t28771),(8,t28772)])
theorem t12002_ok : checkTreeNode 11 72 7 [1,0,0,6,5,4,0,3,0,2] [] [] t12002 = true := by
  dsimp only [t12002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28768_ok,t28769_ok,t28770_ok,t28771_ok,t28772_ok]
  decide +kernel
def t12001 : CertTree := (.branch false t28763 [(1,t28764),(3,t28765),(6,t28766),(8,t28767)])
theorem t12001_ok : checkTreeNode 11 72 7 [1,0,6,0,5,4,0,3,0,2] [] [] t12001 = true := by
  dsimp only [t12001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28763_ok,t28764_ok,t28765_ok,t28766_ok,t28767_ok]
  decide +kernel
def t12000 : CertTree := (.advance 0 2 t28762)
theorem t12000_ok : checkTreeNode 11 72 7 [1,6,0,0,5,4,0,3,0,2] [] [] t12000 = true := by
  dsimp only [t12000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28762_ok]
  decide +kernel
def t11999 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e51e69a3082),(555,p 0x1529281e39cc1ce51a38e1882),(556,p 0xa94940f1ce61638e1882)] [])
theorem t11999_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,0,3,0,2] [6] [] t11999 = true := by
  decide +kernel
def t11998 : CertTree := (.branch false t28757 [(1,t28758),(2,t28759),(4,t28760),(6,t28761)])
theorem t11998_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,0,3,6,2] [] [] t11998 = true := by
  dsimp only [t11998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28757_ok,t28758_ok,t28759_ok,t28760_ok,t28761_ok]
  decide +kernel
def t11997 : CertTree := (.branch false t28752 [(1,t28753),(2,t28754),(4,t28755),(8,t28756)])
theorem t11997_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,6,3,0,2] [] [] t11997 = true := by
  dsimp only [t11997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28752_ok,t28753_ok,t28754_ok,t28755_ok,t28756_ok]
  decide +kernel
def t11996 : CertTree := (.branch false t28747 [(1,t28748),(2,t28749),(6,t28750),(8,t28751)])
theorem t11996_ok : checkTreeNode 11 72 7 [1,0,0,5,6,4,0,3,0,2] [] [] t11996 = true := by
  dsimp only [t11996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28747_ok,t28748_ok,t28749_ok,t28750_ok,t28751_ok]
  decide +kernel
def t11995 : CertTree := (.branch false t28742 [(1,t28743),(4,t28744),(6,t28745),(8,t28746)])
theorem t11995_ok : checkTreeNode 11 72 7 [1,0,6,5,0,4,0,3,0,2] [] [] t11995 = true := by
  dsimp only [t11995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28742_ok,t28743_ok,t28744_ok,t28745_ok,t28746_ok]
  decide +kernel
def t11994 : CertTree := (.advance 0 2 t28741)
theorem t11994_ok : checkTreeNode 11 72 7 [1,6,0,5,0,4,0,3,0,2] [] [] t11994 = true := by
  dsimp only [t11994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28741_ok]
  decide +kernel
def t11993 : CertTree := (.dual 10001 [(185,p 0x1529282a51cc4472906962882),(741,p 0x1529282a41cc3c62905922082),(741,p 0x1529282239cc34629048e1882),(555,p 0xa4a439ce14a50a1082)] [])
theorem t11993_ok : checkTreeNode 11 72 7 [1,0,0,5,0,4,0,3,0,2] [6] [] t11993 = true := by
  decide +kernel
def t3790 : CertTree := (.conflictDup 0 2 8 10)
theorem t3790_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,0,3,4,2] [] [] t3790 = true := by
  decide +kernel
def t3789 : CertTree := (.dual 30 [(1,p 0xaaa89e6962882),(2,p 0xaa279a5922082),(2,p 0x79e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t3789_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,0,3,4,2] [5] [] t3789 = true := by
  decide +kernel
def t3781 : CertTree := (.branch false t12011 [(1,t12012),(2,t12013),(3,t12014),(4,t12015),(6,t12016)])
theorem t3781_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,0,3,5,2] [] [] t3781 = true := by
  dsimp only [t3781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12011_ok,t12012_ok,t12013_ok,t12014_ok,t12015_ok,t12016_ok]
  decide +kernel
def t3780 : CertTree := (.branch false t12005 [(1,t12006),(2,t12007),(3,t12008),(4,t12009),(8,t12010)])
theorem t3780_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,5,3,0,2] [] [] t3780 = true := by
  dsimp only [t3780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12005_ok,t12006_ok,t12007_ok,t12008_ok,t12009_ok,t12010_ok]
  decide +kernel
def t3779 : CertTree := (.branch false t11999 [(1,t12000),(2,t12001),(3,t12002),(6,t12003),(8,t12004)])
theorem t3779_ok : checkTreeNode 11 72 6 [1,0,0,0,5,4,0,3,0,2] [] [] t3779 = true := by
  dsimp only [t3779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11999_ok,t12000_ok,t12001_ok,t12002_ok,t12003_ok,t12004_ok]
  decide +kernel
def t3778 : CertTree := (.branch false t11993 [(1,t11994),(2,t11995),(4,t11996),(6,t11997),(8,t11998)])
theorem t3778_ok : checkTreeNode 11 72 6 [1,0,0,5,0,4,0,3,0,2] [] [] t3778 = true := by
  dsimp only [t3778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11993_ok,t11994_ok,t11995_ok,t11996_ok,t11997_ok,t11998_ok]
  decide +kernel
end Pure11L72
