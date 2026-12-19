import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223871 : CertTree := (.conflictDup 0 3 6 10)
theorem t223871_ok : checkTreeNode 11 72 15 [1,12,10,8,11,6,14,4,3,2] [] [] t223871 = true := by
  decide +kernel
def t223870 : CertTree := (.dual 8 [(1,p 0x2a51cc)] [])
theorem t223870_ok : checkTreeNode 11 72 15 [1,12,10,8,11,6,0,4,3,2] [14] [] t223870 = true := by
  decide +kernel
def t215320 : CertTree := (.branch false t223870 [(6,t223871)])
theorem t215320_ok : checkTreeNode 11 72 14 [1,12,10,8,11,6,0,4,3,2] [] [] t215320 = true := by
  dsimp only [t215320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223870_ok,t223871_ok]
  decide +kernel
def t197805 : CertTree := (.conflictDup 1 3 8 10)
theorem t197805_ok : checkTreeNode 11 72 13 [2,1,12,4,7,10,6,9,5,8] [] [] t197805 = true := by
  decide +kernel
def t197804 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197804_ok : checkTreeNode 11 72 13 [2,1,0,4,7,10,6,9,5,8] [12] [] t197804 = true := by
  decide +kernel
def t197794 : CertTree := (.conflictDup 2 4 6 10)
theorem t197794_ok : checkTreeNode 11 72 13 [1,0,11,10,8,6,12,4,3,2] [] [] t197794 = true := by
  decide +kernel
def t197793 : CertTree := (.conflictDup 0 3 3 6)
theorem t197793_ok : checkTreeNode 11 72 13 [1,12,11,10,8,6,0,4,3,2] [] [] t197793 = true := by
  decide +kernel
def t197792 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197792_ok : checkTreeNode 11 72 13 [1,0,11,10,8,6,0,4,3,2] [12] [] t197792 = true := by
  decide +kernel
def t197791 : CertTree := (.conflictDup 2 4 6 10)
theorem t197791_ok : checkTreeNode 11 72 13 [1,0,10,11,8,6,12,4,3,2] [] [] t197791 = true := by
  decide +kernel
def t197790 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t197790_ok : checkTreeNode 11 72 13 [1,12,10,11,8,6,0,4,3,2] [] [] t197790 = true := by
  decide +kernel
def t197789 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197789_ok : checkTreeNode 11 72 13 [1,0,10,11,8,6,0,4,3,2] [12] [] t197789 = true := by
  decide +kernel
def t197788 : CertTree := (.conflictDup 2 4 6 9)
theorem t197788_ok : checkTreeNode 11 72 13 [1,0,11,8,10,6,12,4,3,2] [] [] t197788 = true := by
  decide +kernel
def t197787 : CertTree := (.conflictDup 0 3 3 6)
theorem t197787_ok : checkTreeNode 11 72 13 [1,12,11,8,10,6,0,4,3,2] [] [] t197787 = true := by
  decide +kernel
def t197786 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197786_ok : checkTreeNode 11 72 13 [1,0,11,8,10,6,0,4,3,2] [12] [] t197786 = true := by
  decide +kernel
def t197785 : CertTree := (.conflictDup 3 5 6 9)
theorem t197785_ok : checkTreeNode 11 72 13 [1,0,10,8,11,6,12,4,3,2] [] [] t197785 = true := by
  decide +kernel
def t197784 : CertTree := (.advance 0 2 t215320)
theorem t197784_ok : checkTreeNode 11 72 13 [1,12,10,8,11,6,0,4,3,2] [] [] t197784 = true := by
  dsimp only [t197784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215320_ok]
  decide +kernel
def t197783 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197783_ok : checkTreeNode 11 72 13 [1,0,10,8,11,6,0,4,3,2] [12] [] t197783 = true := by
  decide +kernel
def t197782 : CertTree := (.conflictDup 2 4 6 10)
theorem t197782_ok : checkTreeNode 11 72 13 [1,0,8,12,10,6,11,4,3,2] [] [] t197782 = true := by
  decide +kernel
def t197781 : CertTree := (.conflictDup 1 3 6 10)
theorem t197781_ok : checkTreeNode 11 72 13 [1,12,8,0,10,6,11,4,3,2] [] [] t197781 = true := by
  decide +kernel
def t197780 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t197780_ok : checkTreeNode 11 72 13 [1,0,8,0,10,6,11,4,3,2] [12] [] t197780 = true := by
  decide +kernel
def t197779 : CertTree := (.conflictDup 3 5 6 10)
theorem t197779_ok : checkTreeNode 11 72 13 [1,0,8,11,10,6,12,4,3,2] [] [] t197779 = true := by
  decide +kernel
def t197778 : CertTree := (.conflictDup 0 3 3 5)
theorem t197778_ok : checkTreeNode 11 72 13 [1,12,8,11,10,6,0,4,3,2] [] [] t197778 = true := by
  decide +kernel
def t197777 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197777_ok : checkTreeNode 11 72 13 [1,0,8,11,10,6,0,4,3,2] [12] [] t197777 = true := by
  decide +kernel
def t197776 : CertTree := (.conflictDup 3 5 6 10)
theorem t197776_ok : checkTreeNode 11 72 13 [1,0,8,10,11,6,12,4,3,2] [] [] t197776 = true := by
  decide +kernel
def t197775 : CertTree := (.conflictDup 0 3 3 5)
theorem t197775_ok : checkTreeNode 11 72 13 [1,12,8,10,11,6,0,4,3,2] [] [] t197775 = true := by
  decide +kernel
def t197774 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197774_ok : checkTreeNode 11 72 13 [1,0,8,10,11,6,0,4,3,2] [12] [] t197774 = true := by
  decide +kernel
def t169675 : CertTree := (.branch false t197804 [(2,t197805)])
theorem t169675_ok : checkTreeNode 11 72 12 [2,1,0,4,7,10,6,9,5,8] [] [] t169675 = true := by
  dsimp only [t169675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197804_ok,t197805_ok]
  decide +kernel
def t169674 : CertTree := (.conflictDup 5 7 7 10)
theorem t169674_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,9,8,5,7] [] [] t169674 = true := by
  decide +kernel
def t169673 : CertTree := (.conflictDup 1 3 8 10)
theorem t169673_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,9,8,5,7] [] [] t169673 = true := by
  decide +kernel
def t169672 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169672_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,9,8,5,7] [11] [] t169672 = true := by
  decide +kernel
def t169671 : CertTree := (.conflictDup 5 7 7 10)
theorem t169671_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,11,8,5,7] [] [] t169671 = true := by
  decide +kernel
def t169670 : CertTree := (.conflictDup 1 3 8 10)
theorem t169670_ok : checkTreeNode 11 72 12 [2,1,11,4,6,9,0,8,5,7] [] [] t169670 = true := by
  decide +kernel
def t169669 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169669_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,0,8,5,7] [11] [] t169669 = true := by
  decide +kernel
def t169668 : CertTree := (.conflictDup 3 6 7 10)
theorem t169668_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,8,9,5,7] [] [] t169668 = true := by
  decide +kernel
def t169667 : CertTree := (.conflictDup 1 3 8 10)
theorem t169667_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,8,9,5,7] [] [] t169667 = true := by
  decide +kernel
def t169666 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169666_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,8,9,5,7] [11] [] t169666 = true := by
  decide +kernel
def t169665 : CertTree := (.conflictDup 4 7 7 10)
theorem t169665_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,8,11,5,7] [] [] t169665 = true := by
  decide +kernel
def t169664 : CertTree := (.conflictDup 1 3 8 10)
theorem t169664_ok : checkTreeNode 11 72 12 [2,1,11,4,6,9,8,0,5,7] [] [] t169664 = true := by
  decide +kernel
def t169663 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169663_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,8,0,5,7] [11] [] t169663 = true := by
  decide +kernel
def t169662 : CertTree := (.conflictDup 4 7 7 10)
theorem t169662_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,9,11,5,7] [] [] t169662 = true := by
  decide +kernel
def t169661 : CertTree := (.conflictDup 1 3 8 10)
theorem t169661_ok : checkTreeNode 11 72 12 [2,1,11,4,6,8,9,0,5,7] [] [] t169661 = true := by
  decide +kernel
def t169660 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169660_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,9,0,5,7] [11] [] t169660 = true := by
  decide +kernel
def t169659 : CertTree := (.conflictDup 5 7 7 10)
theorem t169659_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,9,7,5,8] [] [] t169659 = true := by
  decide +kernel
def t169658 : CertTree := (.conflictDup 1 3 7 9)
theorem t169658_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,9,7,5,8] [] [] t169658 = true := by
  decide +kernel
def t169657 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169657_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,9,7,5,8] [11] [] t169657 = true := by
  decide +kernel
def t169656 : CertTree := (.conflictDup 5 7 7 10)
theorem t169656_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,11,7,5,8] [] [] t169656 = true := by
  decide +kernel
def t169655 : CertTree := (.conflictDup 1 3 7 9)
theorem t169655_ok : checkTreeNode 11 72 12 [2,1,11,4,6,9,0,7,5,8] [] [] t169655 = true := by
  decide +kernel
def t169654 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169654_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,0,7,5,8] [11] [] t169654 = true := by
  decide +kernel
def t169653 : CertTree := (.conflictDup 3 6 6 9)
theorem t169653_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,7,9,5,8] [] [] t169653 = true := by
  decide +kernel
def t169652 : CertTree := (.conflictDup 1 5 7 10)
theorem t169652_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,7,9,5,8] [] [] t169652 = true := by
  decide +kernel
def t169651 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169651_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,7,9,5,8] [11] [] t169651 = true := by
  decide +kernel
def t169650 : CertTree := (.conflictDup 5 7 7 9)
theorem t169650_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,7,11,5,8] [] [] t169650 = true := by
  decide +kernel
def t169649 : CertTree := (.conflictDup 1 4 5 7)
theorem t169649_ok : checkTreeNode 11 72 12 [2,1,11,4,6,9,7,0,5,8] [] [] t169649 = true := by
  decide +kernel
def t169648 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169648_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,7,0,5,8] [11] [] t169648 = true := by
  decide +kernel
def t169581 : CertTree := (.conflictDup 3 5 6 9)
theorem t169581_ok : checkTreeNode 11 72 12 [1,0,0,10,8,6,11,4,3,2] [] [] t169581 = true := by
  decide +kernel
def t169580 : CertTree := (.branch false t197792 [(1,t197793),(6,t197794)])
theorem t169580_ok : checkTreeNode 11 72 12 [1,0,11,10,8,6,0,4,3,2] [] [] t169580 = true := by
  dsimp only [t169580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197792_ok,t197793_ok,t197794_ok]
  decide +kernel
def t169579 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t169579_ok : checkTreeNode 11 72 12 [1,11,0,10,8,6,0,4,3,2] [] [] t169579 = true := by
  decide +kernel
def t169578 : CertTree := (.dual 2 [(1,p 0x38a1082)] [])
theorem t169578_ok : checkTreeNode 11 72 12 [1,0,0,10,8,6,0,4,3,2] [11] [] t169578 = true := by
  decide +kernel
def t169577 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(1666,p 0x10840a1082)] [])
theorem t169577_ok : checkTreeNode 11 72 12 [1,0,10,0,8,6,11,4,3,2] [] [] t169577 = true := by
  decide +kernel
def t169576 : CertTree := (.branch false t197789 [(1,t197790),(6,t197791)])
theorem t169576_ok : checkTreeNode 11 72 12 [1,0,10,11,8,6,0,4,3,2] [] [] t169576 = true := by
  dsimp only [t169576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197789_ok,t197790_ok,t197791_ok]
  decide +kernel
def t169575 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169575_ok : checkTreeNode 11 72 12 [1,11,10,0,8,6,0,4,3,2] [] [] t169575 = true := by
  decide +kernel
def t169574 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t169574_ok : checkTreeNode 11 72 12 [1,0,10,0,8,6,0,4,3,2] [11] [] t169574 = true := by
  decide +kernel
def t169573 : CertTree := (.conflictDup 3 5 6 9)
theorem t169573_ok : checkTreeNode 11 72 12 [1,0,0,8,10,6,11,4,3,2] [] [] t169573 = true := by
  decide +kernel
def t169572 : CertTree := (.branch false t197786 [(1,t197787),(6,t197788)])
theorem t169572_ok : checkTreeNode 11 72 12 [1,0,11,8,10,6,0,4,3,2] [] [] t169572 = true := by
  dsimp only [t169572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197786_ok,t197787_ok,t197788_ok]
  decide +kernel
def t169571 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t169571_ok : checkTreeNode 11 72 12 [1,11,0,8,10,6,0,4,3,2] [] [] t169571 = true := by
  decide +kernel
def t169570 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t169570_ok : checkTreeNode 11 72 12 [1,0,0,8,10,6,0,4,3,2] [11] [] t169570 = true := by
  decide +kernel
def t169569 : CertTree := (.conflictDup 2 4 6 9)
theorem t169569_ok : checkTreeNode 11 72 12 [1,0,10,8,0,6,11,4,3,2] [] [] t169569 = true := by
  decide +kernel
def t169568 : CertTree := (.branch false t197783 [(1,t197784),(6,t197785)])
theorem t169568_ok : checkTreeNode 11 72 12 [1,0,10,8,11,6,0,4,3,2] [] [] t169568 = true := by
  dsimp only [t169568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197783_ok,t197784_ok,t197785_ok]
  decide +kernel
def t169567 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t169567_ok : checkTreeNode 11 72 12 [1,11,10,8,0,6,0,4,3,2] [] [] t169567 = true := by
  decide +kernel
def t169566 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t169566_ok : checkTreeNode 11 72 12 [1,0,10,8,0,6,0,4,3,2] [11] [] t169566 = true := by
  decide +kernel
def t169565 : CertTree := (.branch false t197780 [(1,t197781),(3,t197782)])
theorem t169565_ok : checkTreeNode 11 72 12 [1,0,8,0,10,6,11,4,3,2] [] [] t169565 = true := by
  dsimp only [t169565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197780_ok,t197781_ok,t197782_ok]
  decide +kernel
def t169564 : CertTree := (.branch false t197777 [(1,t197778),(6,t197779)])
theorem t169564_ok : checkTreeNode 11 72 12 [1,0,8,11,10,6,0,4,3,2] [] [] t169564 = true := by
  dsimp only [t169564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197777_ok,t197778_ok,t197779_ok]
  decide +kernel
def t169563 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169563_ok : checkTreeNode 11 72 12 [1,11,8,0,10,6,0,4,3,2] [] [] t169563 = true := by
  decide +kernel
def t169562 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t169562_ok : checkTreeNode 11 72 12 [1,0,8,0,10,6,0,4,3,2] [11] [] t169562 = true := by
  decide +kernel
def t169561 : CertTree := (.conflictDup 2 4 6 9)
theorem t169561_ok : checkTreeNode 11 72 12 [1,0,8,10,0,6,11,4,3,2] [] [] t169561 = true := by
  decide +kernel
def t169560 : CertTree := (.branch false t197774 [(1,t197775),(6,t197776)])
theorem t169560_ok : checkTreeNode 11 72 12 [1,0,8,10,11,6,0,4,3,2] [] [] t169560 = true := by
  dsimp only [t169560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197774_ok,t197775_ok,t197776_ok]
  decide +kernel
def t169559 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t169559_ok : checkTreeNode 11 72 12 [1,11,8,10,0,6,0,4,3,2] [] [] t169559 = true := by
  decide +kernel
def t169558 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t169558_ok : checkTreeNode 11 72 12 [1,0,8,10,0,6,0,4,3,2] [11] [] t169558 = true := by
  decide +kernel
def t132958 : CertTree := (.conflictDup 4 6 6 9)
theorem t132958_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,6,8,5,7] [] [] t132958 = true := by
  decide +kernel
def t132957 : CertTree := (.conflictDup 0 3 7 9)
theorem t132957_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,6,8,5,7] [] [] t132957 = true := by
  decide +kernel
def t132956 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132956_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,6,8,5,7] [10] [] t132956 = true := by
  decide +kernel
def t132955 : CertTree := (.conflictDup 3 6 6 9)
theorem t132955_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,6,10,5,7] [] [] t132955 = true := by
  decide +kernel
def t132954 : CertTree := (.conflictDup 2 4 5 7)
theorem t132954_ok : checkTreeNode 11 72 11 [2,1,10,4,9,8,6,0,5,7] [] [] t132954 = true := by
  decide +kernel
def t132953 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132953_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,6,0,5,7] [10] [] t132953 = true := by
  decide +kernel
def t132952 : CertTree := (.advance 3 5 t169675)
theorem t132952_ok : checkTreeNode 11 72 11 [2,1,0,4,7,10,6,9,5,8] [] [] t132952 = true := by
  dsimp only [t132952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169675_ok]
  decide +kernel
def t132951 : CertTree := (.conflictDup 0 3 8 10)
theorem t132951_ok : checkTreeNode 11 72 11 [2,1,10,4,7,0,6,9,5,8] [] [] t132951 = true := by
  decide +kernel
def t132950 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132950_ok : checkTreeNode 11 72 11 [2,1,0,4,7,0,6,9,5,8] [10] [] t132950 = true := by
  decide +kernel
def t132949 : CertTree := (.conflictDup 5 7 7 9)
theorem t132949_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,6,10,5,8] [] [] t132949 = true := by
  decide +kernel
def t132948 : CertTree := (.conflictDup 0 3 8 10)
theorem t132948_ok : checkTreeNode 11 72 11 [2,1,10,4,7,9,6,0,5,8] [] [] t132948 = true := by
  decide +kernel
def t132947 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132947_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,6,0,5,8] [10] [] t132947 = true := by
  decide +kernel
def t132946 : CertTree := (.conflictDup 3 6 7 10)
theorem t132946_ok : checkTreeNode 11 72 11 [2,1,0,4,10,6,9,8,5,7] [] [] t132946 = true := by
  decide +kernel
def t132945 : CertTree := (.conflictDup 0 3 7 9)
theorem t132945_ok : checkTreeNode 11 72 11 [2,1,10,4,0,6,9,8,5,7] [] [] t132945 = true := by
  decide +kernel
def t132944 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132944_ok : checkTreeNode 11 72 11 [2,1,0,4,0,6,9,8,5,7] [10] [] t132944 = true := by
  decide +kernel
def t132943 : CertTree := (.conflictDup 4 6 7 9)
theorem t132943_ok : checkTreeNode 11 72 11 [2,1,0,4,9,6,8,10,5,7] [] [] t132943 = true := by
  decide +kernel
def t132942 : CertTree := (.conflictDup 2 4 5 7)
theorem t132942_ok : checkTreeNode 11 72 11 [2,1,10,4,9,6,8,0,5,7] [] [] t132942 = true := by
  decide +kernel
def t132941 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132941_ok : checkTreeNode 11 72 11 [2,1,0,4,9,6,8,0,5,7] [10] [] t132941 = true := by
  decide +kernel
def t132940 : CertTree := (.conflictDup 3 6 7 10)
theorem t132940_ok : checkTreeNode 11 72 11 [2,1,0,4,10,6,9,7,5,8] [] [] t132940 = true := by
  decide +kernel
def t132939 : CertTree := (.conflictDup 0 3 8 10)
theorem t132939_ok : checkTreeNode 11 72 11 [2,1,10,4,0,6,9,7,5,8] [] [] t132939 = true := by
  decide +kernel
def t132938 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132938_ok : checkTreeNode 11 72 11 [2,1,0,4,0,6,9,7,5,8] [10] [] t132938 = true := by
  decide +kernel
def t132937 : CertTree := (.branch false t169672 [(2,t169673),(5,t169674)])
theorem t132937_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,9,8,5,7] [] [] t132937 = true := by
  dsimp only [t132937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169672_ok,t169673_ok,t169674_ok]
  decide +kernel
def t132936 : CertTree := (.branch false t169669 [(2,t169670),(6,t169671)])
theorem t132936_ok : checkTreeNode 11 72 11 [2,1,0,4,6,9,0,8,5,7] [] [] t132936 = true := by
  dsimp only [t132936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169669_ok,t169670_ok,t169671_ok]
  decide +kernel
def t132935 : CertTree := (.branch false t169666 [(2,t169667),(5,t169668)])
theorem t132935_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,8,9,5,7] [] [] t132935 = true := by
  dsimp only [t132935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169666_ok,t169667_ok,t169668_ok]
  decide +kernel
def t132934 : CertTree := (.branch false t169663 [(2,t169664),(7,t169665)])
theorem t132934_ok : checkTreeNode 11 72 11 [2,1,0,4,6,9,8,0,5,7] [] [] t132934 = true := by
  dsimp only [t132934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169663_ok,t169664_ok,t169665_ok]
  decide +kernel
def t132933 : CertTree := (.branch false t169660 [(2,t169661),(7,t169662)])
theorem t132933_ok : checkTreeNode 11 72 11 [2,1,0,4,6,8,9,0,5,7] [] [] t132933 = true := by
  dsimp only [t132933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169660_ok,t169661_ok,t169662_ok]
  decide +kernel
def t132932 : CertTree := (.branch false t169657 [(2,t169658),(5,t169659)])
theorem t132932_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,9,7,5,8] [] [] t132932 = true := by
  dsimp only [t132932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169657_ok,t169658_ok,t169659_ok]
  decide +kernel
def t132931 : CertTree := (.branch false t169654 [(2,t169655),(6,t169656)])
theorem t132931_ok : checkTreeNode 11 72 11 [2,1,0,4,6,9,0,7,5,8] [] [] t132931 = true := by
  dsimp only [t132931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169654_ok,t169655_ok,t169656_ok]
  decide +kernel
def t132930 : CertTree := (.branch false t169651 [(2,t169652),(5,t169653)])
theorem t132930_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,7,9,5,8] [] [] t132930 = true := by
  dsimp only [t132930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169651_ok,t169652_ok,t169653_ok]
  decide +kernel
def t132929 : CertTree := (.branch false t169648 [(2,t169649),(7,t169650)])
theorem t132929_ok : checkTreeNode 11 72 11 [2,1,0,4,6,9,7,0,5,8] [] [] t132929 = true := by
  dsimp only [t132929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169648_ok,t169649_ok,t169650_ok]
  decide +kernel
def t132751 : CertTree := (.conflictDup 4 6 6 8)
theorem t132751_ok : checkTreeNode 11 72 11 [1,0,0,0,8,6,10,4,3,2] [] [] t132751 = true := by
  decide +kernel
def t132750 : CertTree := (.branch false t169578 [(1,t169579),(2,t169580),(6,t169581)])
theorem t132750_ok : checkTreeNode 11 72 11 [1,0,0,10,8,6,0,4,3,2] [] [] t132750 = true := by
  dsimp only [t132750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169578_ok,t169579_ok,t169580_ok,t169581_ok]
  decide +kernel
def t132749 : CertTree := (.branch false t169574 [(1,t169575),(3,t169576),(6,t169577)])
theorem t132749_ok : checkTreeNode 11 72 11 [1,0,10,0,8,6,0,4,3,2] [] [] t132749 = true := by
  dsimp only [t132749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169574_ok,t169575_ok,t169576_ok,t169577_ok]
  decide +kernel
def t132748 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t132748_ok : checkTreeNode 11 72 11 [1,10,0,0,8,6,0,4,3,2] [] [] t132748 = true := by
  decide +kernel
def t132747 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t132747_ok : checkTreeNode 11 72 11 [1,0,0,0,8,6,0,4,3,2] [10] [] t132747 = true := by
  decide +kernel
def t132746 : CertTree := (.dual 10000 [(1667,p 0x34529048e1882),(1666,p 0x34529048a1082)] [])
theorem t132746_ok : checkTreeNode 11 72 11 [1,0,0,8,0,6,10,4,3,2] [] [] t132746 = true := by
  decide +kernel
def t132745 : CertTree := (.branch false t169570 [(1,t169571),(2,t169572),(6,t169573)])
theorem t132745_ok : checkTreeNode 11 72 11 [1,0,0,8,10,6,0,4,3,2] [] [] t132745 = true := by
  dsimp only [t132745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169570_ok,t169571_ok,t169572_ok,t169573_ok]
  decide +kernel
def t132744 : CertTree := (.branch false t169566 [(1,t169567),(4,t169568),(6,t169569)])
theorem t132744_ok : checkTreeNode 11 72 11 [1,0,10,8,0,6,0,4,3,2] [] [] t132744 = true := by
  dsimp only [t132744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169566_ok,t169567_ok,t169568_ok,t169569_ok]
  decide +kernel
def t132743 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t132743_ok : checkTreeNode 11 72 11 [1,10,0,8,0,6,0,4,3,2] [] [] t132743 = true := by
  decide +kernel
def t132742 : CertTree := (.dual 8 [(1,p 0x2a41cc3c62905922082),(1,p 0xe738629438a1082)] [])
theorem t132742_ok : checkTreeNode 11 72 11 [1,0,0,8,0,6,0,4,3,2] [10] [] t132742 = true := by
  decide +kernel
def t132741 : CertTree := (.dual 4 [(1,p 0x34b10830e1882),(1,p 0x162108)] [])
theorem t132741_ok : checkTreeNode 11 72 11 [1,0,8,0,0,6,10,4,3,2] [] [] t132741 = true := by
  decide +kernel
def t132740 : CertTree := (.branch false t169562 [(1,t169563),(3,t169564),(6,t169565)])
theorem t132740_ok : checkTreeNode 11 72 11 [1,0,8,0,10,6,0,4,3,2] [] [] t132740 = true := by
  dsimp only [t132740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169562_ok,t169563_ok,t169564_ok,t169565_ok]
  decide +kernel
def t132739 : CertTree := (.branch false t169558 [(1,t169559),(4,t169560),(6,t169561)])
theorem t132739_ok : checkTreeNode 11 72 11 [1,0,8,10,0,6,0,4,3,2] [] [] t132739 = true := by
  dsimp only [t132739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169558_ok,t169559_ok,t169560_ok,t169561_ok]
  decide +kernel
def t132738 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t132738_ok : checkTreeNode 11 72 11 [1,10,8,0,0,6,0,4,3,2] [] [] t132738 = true := by
  decide +kernel
def t132737 : CertTree := (.dual 8 [(1,p 0x2a41cc3cd1483122082),(1,p 0xe738d10840a1082)] [])
theorem t132737_ok : checkTreeNode 11 72 11 [1,0,8,0,0,6,0,4,3,2] [10] [] t132737 = true := by
  decide +kernel
def t93278 : CertTree := (.branch false t132956 [(2,t132957),(4,t132958)])
theorem t93278_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,6,8,5,7] [] [] t93278 = true := by
  dsimp only [t93278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132956_ok,t132957_ok,t132958_ok]
  decide +kernel
def t93277 : CertTree := (.conflictDup 3 5 7 9)
theorem t93277_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,6,8,5,7] [] [] t93277 = true := by
  decide +kernel
def t93276 : CertTree := (.conflictDup 0 3 8 10)
theorem t93276_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,6,8,5,7] [] [] t93276 = true := by
  decide +kernel
def t93275 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93275_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,6,8,5,7] [9] [] t93275 = true := by
  decide +kernel
def t93274 : CertTree := (.conflictDup 5 7 7 9)
theorem t93274_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,6,9,5,7] [] [] t93274 = true := by
  decide +kernel
def t93273 : CertTree := (.branch false t132953 [(2,t132954),(7,t132955)])
theorem t93273_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,6,0,5,7] [] [] t93273 = true := by
  dsimp only [t93273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132953_ok,t132954_ok,t132955_ok]
  decide +kernel
def t93272 : CertTree := (.conflictDup 0 3 8 10)
theorem t93272_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,6,0,5,7] [] [] t93272 = true := by
  decide +kernel
def t93271 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93271_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,6,0,5,7] [9] [] t93271 = true := by
  decide +kernel
def t93270 : CertTree := (.branch false t132950 [(2,t132951),(5,t132952)])
theorem t93270_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,6,9,5,8] [] [] t93270 = true := by
  dsimp only [t93270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132950_ok,t132951_ok,t132952_ok]
  decide +kernel
def t93269 : CertTree := (.branch false t132947 [(2,t132948),(7,t132949)])
theorem t93269_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,6,0,5,8] [] [] t93269 = true := by
  dsimp only [t93269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132947_ok,t132948_ok,t132949_ok]
  decide +kernel
def t93268 : CertTree := (.conflictDup 2 4 8 10)
theorem t93268_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,6,0,5,8] [] [] t93268 = true := by
  decide +kernel
def t93267 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93267_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,6,0,5,8] [9] [] t93267 = true := by
  decide +kernel
def t93266 : CertTree := (.branch false t132944 [(2,t132945),(4,t132946)])
theorem t93266_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,9,8,5,7] [] [] t93266 = true := by
  dsimp only [t93266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132944_ok,t132945_ok,t132946_ok]
  decide +kernel
def t93265 : CertTree := (.conflictDup 3 5 7 9)
theorem t93265_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,0,8,5,7] [] [] t93265 = true := by
  decide +kernel
def t93264 : CertTree := (.conflictDup 0 3 8 10)
theorem t93264_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,0,8,5,7] [] [] t93264 = true := by
  decide +kernel
def t93263 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93263_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,0,8,5,7] [9] [] t93263 = true := by
  decide +kernel
def t93262 : CertTree := (.conflictDup 5 7 7 9)
theorem t93262_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,8,9,5,7] [] [] t93262 = true := by
  decide +kernel
def t93261 : CertTree := (.branch false t132941 [(2,t132942),(7,t132943)])
theorem t93261_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,8,0,5,7] [] [] t93261 = true := by
  dsimp only [t93261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132941_ok,t132942_ok,t132943_ok]
  decide +kernel
def t93260 : CertTree := (.conflictDup 0 3 8 10)
theorem t93260_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,8,0,5,7] [] [] t93260 = true := by
  decide +kernel
def t93259 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93259_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,8,0,5,7] [9] [] t93259 = true := by
  decide +kernel
def t93258 : CertTree := (.branch false t132938 [(2,t132939),(4,t132940)])
theorem t93258_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,9,7,5,8] [] [] t93258 = true := by
  dsimp only [t93258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132938_ok,t132939_ok,t132940_ok]
  decide +kernel
def t93257 : CertTree := (.conflictDup 3 5 8 10)
theorem t93257_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,0,7,5,8] [] [] t93257 = true := by
  decide +kernel
def t93256 : CertTree := (.conflictDup 2 4 8 10)
theorem t93256_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,0,7,5,8] [] [] t93256 = true := by
  decide +kernel
def t93255 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93255_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,0,7,5,8] [9] [] t93255 = true := by
  decide +kernel
def t93254 : CertTree := (.advance 3 5 t132937)
theorem t93254_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,9,8,5,7] [] [] t93254 = true := by
  dsimp only [t93254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132937_ok]
  decide +kernel
def t93253 : CertTree := (.advance 3 5 t132936)
theorem t93253_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,0,8,5,7] [] [] t93253 = true := by
  dsimp only [t93253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132936_ok]
  decide +kernel
def t93252 : CertTree := (.conflictDup 0 3 8 10)
theorem t93252_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,0,8,5,7] [] [] t93252 = true := by
  decide +kernel
def t93251 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93251_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,0,8,5,7] [9] [] t93251 = true := by
  decide +kernel
def t93250 : CertTree := (.advance 3 5 t132935)
theorem t93250_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,8,9,5,7] [] [] t93250 = true := by
  dsimp only [t93250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132935_ok]
  decide +kernel
def t93249 : CertTree := (.advance 3 5 t132934)
theorem t93249_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,8,0,5,7] [] [] t93249 = true := by
  dsimp only [t93249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132934_ok]
  decide +kernel
def t93248 : CertTree := (.conflictDup 0 3 8 10)
theorem t93248_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,8,0,5,7] [] [] t93248 = true := by
  decide +kernel
def t93247 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93247_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,8,0,5,7] [9] [] t93247 = true := by
  decide +kernel
def t93246 : CertTree := (.conflictDup 4 6 7 9)
theorem t93246_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,9,5,7] [] [] t93246 = true := by
  decide +kernel
def t93245 : CertTree := (.advance 3 5 t132933)
theorem t93245_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,9,0,5,7] [] [] t93245 = true := by
  dsimp only [t93245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132933_ok]
  decide +kernel
def t93244 : CertTree := (.conflictDup 0 3 8 10)
theorem t93244_ok : checkTreeNode 11 72 10 [2,1,9,4,6,8,0,0,5,7] [] [] t93244 = true := by
  decide +kernel
def t93243 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93243_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,0,5,7] [9] [] t93243 = true := by
  decide +kernel
def t93242 : CertTree := (.advance 3 5 t132932)
theorem t93242_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,9,7,5,8] [] [] t93242 = true := by
  dsimp only [t93242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132932_ok]
  decide +kernel
def t93241 : CertTree := (.advance 3 5 t132931)
theorem t93241_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,0,7,5,8] [] [] t93241 = true := by
  dsimp only [t93241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132931_ok]
  decide +kernel
def t93240 : CertTree := (.conflictDup 2 4 8 10)
theorem t93240_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,0,7,5,8] [] [] t93240 = true := by
  decide +kernel
def t93239 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93239_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,0,7,5,8] [9] [] t93239 = true := by
  decide +kernel
def t93238 : CertTree := (.conflictDup 4 6 8 10)
theorem t93238_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,7,5,9] [] [] t93238 = true := by
  decide +kernel
def t93237 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t93237_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,9,7,5,0] [] [] t93237 = true := by
  decide +kernel
def t93236 : CertTree := (.conflictDup 0 3 7 9)
theorem t93236_ok : checkTreeNode 11 72 10 [2,1,9,4,6,8,0,7,5,0] [] [] t93236 = true := by
  decide +kernel
def t93235 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t93235_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,7,5,0] [9] [] t93235 = true := by
  decide +kernel
def t93234 : CertTree := (.advance 3 5 t132930)
theorem t93234_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,7,9,5,8] [] [] t93234 = true := by
  dsimp only [t93234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132930_ok]
  decide +kernel
def t93233 : CertTree := (.advance 3 5 t132929)
theorem t93233_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,7,0,5,8] [] [] t93233 = true := by
  dsimp only [t93233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132929_ok]
  decide +kernel
def t93232 : CertTree := (.conflictDup 2 4 8 10)
theorem t93232_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,7,0,5,8] [] [] t93232 = true := by
  decide +kernel
def t93231 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93231_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,7,0,5,8] [9] [] t93231 = true := by
  decide +kernel
def t92966 : CertTree := (.branch false t132747 [(1,t132748),(2,t132749),(3,t132750),(6,t132751)])
theorem t92966_ok : checkTreeNode 11 72 10 [1,0,0,0,8,6,0,4,3,2] [] [] t92966 = true := by
  dsimp only [t92966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132747_ok,t132748_ok,t132749_ok,t132750_ok,t132751_ok]
  decide +kernel
def t92965 : CertTree := (.branch false t132742 [(1,t132743),(2,t132744),(4,t132745),(6,t132746)])
theorem t92965_ok : checkTreeNode 11 72 10 [1,0,0,8,0,6,0,4,3,2] [] [] t92965 = true := by
  dsimp only [t92965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132742_ok,t132743_ok,t132744_ok,t132745_ok,t132746_ok]
  decide +kernel
def t92964 : CertTree := (.branch false t132737 [(1,t132738),(3,t132739),(4,t132740),(6,t132741)])
theorem t92964_ok : checkTreeNode 11 72 10 [1,0,8,0,0,6,0,4,3,2] [] [] t92964 = true := by
  dsimp only [t92964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132737_ok,t132738_ok,t132739_ok,t132740_ok,t132741_ok]
  decide +kernel
def t56484 : CertTree := (.branch false t93275 [(2,t93276),(4,t93277),(5,t93278)])
theorem t56484_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,8,5,7] [] [] t56484 = true := by
  dsimp only [t56484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93275_ok,t93276_ok,t93277_ok,t93278_ok]
  decide +kernel
def t56483 : CertTree := (.branch false t93271 [(2,t93272),(4,t93273),(7,t93274)])
theorem t56483_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,6,0,5,7] [] [] t56483 = true := by
  dsimp only [t56483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93271_ok,t93272_ok,t93273_ok,t93274_ok]
  decide +kernel
def t56482 : CertTree := (.conflictDup 3 5 8 10)
theorem t56482_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,6,0,5,7] [] [] t56482 = true := by
  decide +kernel
def t56481 : CertTree := (.conflictDup 2 4 8 10)
theorem t56481_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,6,0,5,7] [] [] t56481 = true := by
  decide +kernel
def t56480 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t56480_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,0,5,7] [8] [] t56480 = true := by
  decide +kernel
def t56479 : CertTree := (.conflictDup 6 8 8 10)
theorem t56479_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,7,5,8] [] [] t56479 = true := by
  decide +kernel
def t56478 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t56478_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,6,7,5,0] [] [] t56478 = true := by
  decide +kernel
def t56477 : CertTree := (.conflictDup 3 5 7 9)
theorem t56477_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,6,7,5,0] [] [] t56477 = true := by
  decide +kernel
def t56476 : CertTree := (.conflictDup 2 4 7 9)
theorem t56476_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,6,7,5,0] [] [] t56476 = true := by
  decide +kernel
def t56475 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t56475_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,7,5,0] [8] [] t56475 = true := by
  decide +kernel
def t56474 : CertTree := (.conflictDup 5 7 8 10)
theorem t56474_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,6,0,5,8] [] [] t56474 = true := by
  decide +kernel
def t56473 : CertTree := (.conflictDup 5 7 7 9)
theorem t56473_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,6,8,5,0] [] [] t56473 = true := by
  decide +kernel
def t56472 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t56472_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,6,0,5,0] [] [] t56472 = true := by
  decide +kernel
def t56471 : CertTree := (.conflictDup 1 4 5 7)
theorem t56471_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,6,0,5,0] [] [] t56471 = true := by
  decide +kernel
def t56470 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t56470_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,6,0,5,0] [8] [] t56470 = true := by
  decide +kernel
def t56469 : CertTree := (.branch false t93267 [(2,t93268),(5,t93269),(7,t93270)])
theorem t56469_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,6,0,5,8] [] [] t56469 = true := by
  dsimp only [t56469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93267_ok,t93268_ok,t93269_ok,t93270_ok]
  decide +kernel
def t56468 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56468_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,6,8,5,0] [] [] t56468 = true := by
  decide +kernel
def t56467 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t56467_ok : checkTreeNode 11 72 9 [2,1,0,4,7,8,6,0,5,0] [] [] t56467 = true := by
  decide +kernel
def t56466 : CertTree := (.conflictDup 0 3 3 5)
theorem t56466_ok : checkTreeNode 11 72 9 [2,1,8,4,7,0,6,0,5,0] [] [] t56466 = true := by
  decide +kernel
def t56465 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t56465_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,6,0,5,0] [8] [] t56465 = true := by
  decide +kernel
def t56464 : CertTree := (.branch false t93263 [(2,t93264),(4,t93265),(6,t93266)])
theorem t56464_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,8,5,7] [] [] t56464 = true := by
  dsimp only [t56464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93263_ok,t93264_ok,t93265_ok,t93266_ok]
  decide +kernel
def t56463 : CertTree := (.branch false t93259 [(2,t93260),(4,t93261),(7,t93262)])
theorem t56463_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,8,0,5,7] [] [] t56463 = true := by
  dsimp only [t56463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93259_ok,t93260_ok,t93261_ok,t93262_ok]
  decide +kernel
def t56462 : CertTree := (.conflictDup 3 5 8 10)
theorem t56462_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,0,0,5,7] [] [] t56462 = true := by
  decide +kernel
def t56461 : CertTree := (.conflictDup 2 4 8 10)
theorem t56461_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,0,0,5,7] [] [] t56461 = true := by
  decide +kernel
def t56460 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t56460_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,0,5,7] [8] [] t56460 = true := by
  decide +kernel
def t56459 : CertTree := (.branch false t93255 [(2,t93256),(4,t93257),(6,t93258)])
theorem t56459_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,7,5,8] [] [] t56459 = true := by
  dsimp only [t56459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93255_ok,t93256_ok,t93257_ok,t93258_ok]
  decide +kernel
def t56458 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t56458_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,8,7,5,0] [] [] t56458 = true := by
  decide +kernel
def t56457 : CertTree := (.conflictDup 3 5 7 9)
theorem t56457_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,0,7,5,0] [] [] t56457 = true := by
  decide +kernel
def t56456 : CertTree := (.conflictDup 2 4 7 9)
theorem t56456_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,0,7,5,0] [] [] t56456 = true := by
  decide +kernel
def t56455 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t56455_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,7,5,0] [8] [] t56455 = true := by
  decide +kernel
def t56454 : CertTree := (.conflictDup 5 7 8 10)
theorem t56454_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,7,0,5,8] [] [] t56454 = true := by
  decide +kernel
def t56453 : CertTree := (.conflictDup 5 7 7 9)
theorem t56453_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,7,8,5,0] [] [] t56453 = true := by
  decide +kernel
def t56452 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56452_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,7,0,5,0] [] [] t56452 = true := by
  decide +kernel
def t56451 : CertTree := (.conflictDup 1 4 5 7)
theorem t56451_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,7,0,5,0] [] [] t56451 = true := by
  decide +kernel
def t56450 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t56450_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,7,0,5,0] [8] [] t56450 = true := by
  decide +kernel
def t56449 : CertTree := (.conflictDup 4 6 8 10)
theorem t56449_ok : checkTreeNode 11 72 9 [2,1,0,4,7,6,0,0,5,8] [] [] t56449 = true := by
  decide +kernel
def t56448 : CertTree := (.conflictDup 4 6 7 9)
theorem t56448_ok : checkTreeNode 11 72 9 [2,1,0,4,7,6,0,8,5,0] [] [] t56448 = true := by
  decide +kernel
def t56447 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56447_ok : checkTreeNode 11 72 9 [2,1,0,4,7,6,8,0,5,0] [] [] t56447 = true := by
  decide +kernel
def t56446 : CertTree := (.conflictDup 1 4 4 6)
theorem t56446_ok : checkTreeNode 11 72 9 [2,1,8,4,7,6,0,0,5,0] [] [] t56446 = true := by
  decide +kernel
def t56445 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t56445_ok : checkTreeNode 11 72 9 [2,1,0,4,7,6,0,0,5,0] [8] [] t56445 = true := by
  decide +kernel
def t56444 : CertTree := (.branch false t93251 [(2,t93252),(5,t93253),(6,t93254)])
theorem t56444_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,8,5,7] [] [] t56444 = true := by
  dsimp only [t56444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93251_ok,t93252_ok,t93253_ok,t93254_ok]
  decide +kernel
def t56443 : CertTree := (.branch false t93247 [(2,t93248),(5,t93249),(7,t93250)])
theorem t56443_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,8,0,5,7] [] [] t56443 = true := by
  dsimp only [t56443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93247_ok,t93248_ok,t93249_ok,t93250_ok]
  decide +kernel
def t56442 : CertTree := (.branch false t93243 [(2,t93244),(6,t93245),(7,t93246)])
theorem t56442_ok : checkTreeNode 11 72 9 [2,1,0,4,6,8,0,0,5,7] [] [] t56442 = true := by
  dsimp only [t56442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93243_ok,t93244_ok,t93245_ok,t93246_ok]
  decide +kernel
def t56441 : CertTree := (.conflictDup 2 4 8 10)
theorem t56441_ok : checkTreeNode 11 72 9 [2,1,8,4,6,0,0,0,5,7] [] [] t56441 = true := by
  decide +kernel
def t56440 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t56440_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,0,5,7] [8] [] t56440 = true := by
  decide +kernel
def t56439 : CertTree := (.branch false t93239 [(2,t93240),(5,t93241),(6,t93242)])
theorem t56439_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,7,5,8] [] [] t56439 = true := by
  dsimp only [t56439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93239_ok,t93240_ok,t93241_ok,t93242_ok]
  decide +kernel
def t56438 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56438_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,8,7,5,0] [] [] t56438 = true := by
  decide +kernel
def t56437 : CertTree := (.branch false t93235 [(2,t93236),(6,t93237),(9,t93238)])
theorem t56437_ok : checkTreeNode 11 72 9 [2,1,0,4,6,8,0,7,5,0] [] [] t56437 = true := by
  dsimp only [t56437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93235_ok,t93236_ok,t93237_ok,t93238_ok]
  decide +kernel
def t56436 : CertTree := (.conflictDup 2 4 7 9)
theorem t56436_ok : checkTreeNode 11 72 9 [2,1,8,4,6,0,0,7,5,0] [] [] t56436 = true := by
  decide +kernel
def t56435 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56435_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,7,5,0] [8] [] t56435 = true := by
  decide +kernel
def t56434 : CertTree := (.branch false t93231 [(2,t93232),(5,t93233),(7,t93234)])
theorem t56434_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,7,0,5,8] [] [] t56434 = true := by
  dsimp only [t56434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93231_ok,t93232_ok,t93233_ok,t93234_ok]
  decide +kernel
def t56433 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56433_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,7,8,5,0] [] [] t56433 = true := by
  decide +kernel
def t56432 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56432_ok : checkTreeNode 11 72 9 [2,1,0,4,6,8,7,0,5,0] [] [] t56432 = true := by
  decide +kernel
def t56431 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t56431_ok : checkTreeNode 11 72 9 [2,1,8,4,6,0,7,0,5,0] [] [] t56431 = true := by
  decide +kernel
def t56430 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t56430_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,7,0,5,0] [8] [] t56430 = true := by
  decide +kernel
def t56429 : CertTree := (.conflictDup 4 6 8 10)
theorem t56429_ok : checkTreeNode 11 72 9 [2,1,0,4,6,7,0,0,5,8] [] [] t56429 = true := by
  decide +kernel
def t56428 : CertTree := (.conflictDup 4 6 7 9)
theorem t56428_ok : checkTreeNode 11 72 9 [2,1,0,4,6,7,0,8,5,0] [] [] t56428 = true := by
  decide +kernel
def t56427 : CertTree := (.dual 9997 [(625,p 0xa94a49529071483094144a0834618830c2),(208,p 0x54a524a948389418420a34618830c2)] [])
theorem t56427_ok : checkTreeNode 11 72 9 [2,1,0,4,6,7,8,0,5,0] [] [] t56427 = true := by
  decide +kernel
def t56426 : CertTree := (.conflictDup 1 4 4 6)
theorem t56426_ok : checkTreeNode 11 72 9 [2,1,8,4,6,7,0,0,5,0] [] [] t56426 = true := by
  decide +kernel
def t56425 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t56425_ok : checkTreeNode 11 72 9 [2,1,0,4,6,7,0,0,5,0] [8] [] t56425 = true := by
  decide +kernel
def t56204 : CertTree := (.dual 8 [(1,p 0x79a5922082),(1,p 0x69238a1082)] [])
theorem t56204_ok : checkTreeNode 11 72 9 [1,0,0,0,0,6,8,4,3,2] [] [] t56204 = true := by
  decide +kernel
def t56203 : CertTree := (.advance 7 10 t92966)
theorem t56203_ok : checkTreeNode 11 72 9 [1,0,0,0,8,6,0,4,3,2] [] [] t56203 = true := by
  dsimp only [t56203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92966_ok]
  decide +kernel
def t56202 : CertTree := (.advance 7 10 t92965)
theorem t56202_ok : checkTreeNode 11 72 9 [1,0,0,8,0,6,0,4,3,2] [] [] t56202 = true := by
  dsimp only [t56202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92965_ok]
  decide +kernel
def t56201 : CertTree := (.advance 7 10 t92964)
theorem t56201_ok : checkTreeNode 11 72 9 [1,0,8,0,0,6,0,4,3,2] [] [] t56201 = true := by
  dsimp only [t56201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92964_ok]
  decide +kernel
def t56200 : CertTree := (.conflictDup 0 2 7 10)
theorem t56200_ok : checkTreeNode 11 72 9 [1,8,0,0,0,6,0,4,3,2] [] [] t56200 = true := by
  decide +kernel
def t56199 : CertTree := (.dual 8 [(1,p 0x54839879a5922082),(1,p 0x739c69238a1082)] [])
theorem t56199_ok : checkTreeNode 11 72 9 [1,0,0,0,0,6,0,4,3,2] [8] [] t56199 = true := by
  decide +kernel
def t29081 : CertTree := (.branch false t56480 [(2,t56481),(4,t56482),(5,t56483),(7,t56484)])
theorem t29081_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,0,5,7] [] [] t29081 = true := by
  dsimp only [t29081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56480_ok,t56481_ok,t56482_ok,t56483_ok,t56484_ok]
  decide +kernel
def t29080 : CertTree := (.branch false t56475 [(2,t56476),(4,t56477),(5,t56478),(9,t56479)])
theorem t29080_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,7,5,0] [] [] t29080 = true := by
  dsimp only [t29080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56475_ok,t56476_ok,t56477_ok,t56478_ok,t56479_ok]
  decide +kernel
def t29079 : CertTree := (.branch false t56470 [(2,t56471),(4,t56472),(7,t56473),(9,t56474)])
theorem t29079_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,6,0,5,0] [] [] t29079 = true := by
  dsimp only [t29079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56470_ok,t56471_ok,t56472_ok,t56473_ok,t56474_ok]
  decide +kernel
def t29078 : CertTree := (.branch false t56465 [(2,t56466),(5,t56467),(7,t56468),(9,t56469)])
theorem t29078_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,6,0,5,0] [] [] t29078 = true := by
  dsimp only [t29078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56465_ok,t56466_ok,t56467_ok,t56468_ok,t56469_ok]
  decide +kernel
def t29077 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29077_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,6,0,5,0] [] [] t29077 = true := by
  decide +kernel
def t29076 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29076_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,0,5,0] [7] [] t29076 = true := by
  decide +kernel
def t29075 : CertTree := (.branch false t56460 [(2,t56461),(4,t56462),(6,t56463),(7,t56464)])
theorem t29075_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,0,5,7] [] [] t29075 = true := by
  dsimp only [t29075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56460_ok,t56461_ok,t56462_ok,t56463_ok,t56464_ok]
  decide +kernel
def t29074 : CertTree := (.branch false t56455 [(2,t56456),(4,t56457),(6,t56458),(9,t56459)])
theorem t29074_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,7,5,0] [] [] t29074 = true := by
  dsimp only [t29074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56455_ok,t56456_ok,t56457_ok,t56458_ok,t56459_ok]
  decide +kernel
def t29073 : CertTree := (.branch false t56450 [(2,t56451),(4,t56452),(7,t56453),(9,t56454)])
theorem t29073_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,7,0,5,0] [] [] t29073 = true := by
  dsimp only [t29073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56450_ok,t56451_ok,t56452_ok,t56453_ok,t56454_ok]
  decide +kernel
def t29072 : CertTree := (.branch false t56445 [(2,t56446),(6,t56447),(7,t56448),(9,t56449)])
theorem t29072_ok : checkTreeNode 11 72 8 [2,1,0,4,7,6,0,0,5,0] [] [] t29072 = true := by
  dsimp only [t29072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56445_ok,t56446_ok,t56447_ok,t56448_ok,t56449_ok]
  decide +kernel
def t29071 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t29071_ok : checkTreeNode 11 72 8 [2,1,7,4,0,6,0,0,5,0] [] [] t29071 = true := by
  decide +kernel
def t29070 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t29070_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,0,5,0] [7] [] t29070 = true := by
  decide +kernel
def t29069 : CertTree := (.branch false t56440 [(2,t56441),(5,t56442),(6,t56443),(7,t56444)])
theorem t29069_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,0,5,7] [] [] t29069 = true := by
  dsimp only [t29069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56440_ok,t56441_ok,t56442_ok,t56443_ok,t56444_ok]
  decide +kernel
def t29068 : CertTree := (.branch false t56435 [(2,t56436),(5,t56437),(6,t56438),(9,t56439)])
theorem t29068_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,7,5,0] [] [] t29068 = true := by
  dsimp only [t29068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56435_ok,t56436_ok,t56437_ok,t56438_ok,t56439_ok]
  decide +kernel
def t29067 : CertTree := (.branch false t56430 [(2,t56431),(5,t56432),(7,t56433),(9,t56434)])
theorem t29067_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,7,0,5,0] [] [] t29067 = true := by
  dsimp only [t29067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56430_ok,t56431_ok,t56432_ok,t56433_ok,t56434_ok]
  decide +kernel
def t29066 : CertTree := (.branch false t56425 [(2,t56426),(6,t56427),(7,t56428),(9,t56429)])
theorem t29066_ok : checkTreeNode 11 72 8 [2,1,0,4,6,7,0,0,5,0] [] [] t29066 = true := by
  dsimp only [t29066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56425_ok,t56426_ok,t56427_ok,t56428_ok,t56429_ok]
  decide +kernel
def t29065 : CertTree := (.conflictDup 0 3 3 5)
theorem t29065_ok : checkTreeNode 11 72 8 [2,1,7,4,6,0,0,0,5,0] [] [] t29065 = true := by
  decide +kernel
def t29064 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t29064_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,0,5,0] [7] [] t29064 = true := by
  decide +kernel
def t28967 : CertTree := (.branch false t56199 [(1,t56200),(2,t56201),(3,t56202),(4,t56203),(6,t56204)])
theorem t28967_ok : checkTreeNode 11 72 8 [1,0,0,0,0,6,0,4,3,2] [] [] t28967 = true := by
  dsimp only [t28967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56199_ok,t56200_ok,t56201_ok,t56202_ok,t56203_ok,t56204_ok]
  decide +kernel
def t12120 : CertTree := (.branch false t29076 [(2,t29077),(4,t29078),(5,t29079),(7,t29080),(9,t29081)])
theorem t12120_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,6,0,5,0] [] [] t12120 = true := by
  dsimp only [t12120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29076_ok,t29077_ok,t29078_ok,t29079_ok,t29080_ok,t29081_ok]
  decide +kernel
def t12119 : CertTree := (.branch false t29070 [(2,t29071),(4,t29072),(6,t29073),(7,t29074),(9,t29075)])
theorem t12119_ok : checkTreeNode 11 72 7 [2,1,0,4,0,6,0,0,5,0] [] [] t12119 = true := by
  dsimp only [t12119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29070_ok,t29071_ok,t29072_ok,t29073_ok,t29074_ok,t29075_ok]
  decide +kernel
def t12118 : CertTree := (.branch false t29064 [(2,t29065),(5,t29066),(6,t29067),(7,t29068),(9,t29069)])
theorem t12118_ok : checkTreeNode 11 72 7 [2,1,0,4,6,0,0,0,5,0] [] [] t12118 = true := by
  dsimp only [t12118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29064_ok,t29065_ok,t29066_ok,t29067_ok,t29068_ok,t29069_ok]
  decide +kernel
def t12117 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t12117_ok : checkTreeNode 11 72 7 [2,1,6,4,0,0,0,0,5,0] [] [] t12117 = true := by
  decide +kernel
def t12116 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t12116_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,0,5,0] [6] [] t12116 = true := by
  decide +kernel
def t12087 : CertTree := (.dual 10000 [(833,p 0x2279658e1882),(834,p 0x1e69648e1882),(833,p 0x1e59648a1082),(833,p 0x1e59638a1082)] [])
theorem t12087_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,6,4,3,2] [] [] t12087 = true := by
  decide +kernel
def t12086 : CertTree := (.advance 7 9 t28967)
theorem t12086_ok : checkTreeNode 11 72 7 [1,0,0,0,0,6,0,4,3,2] [] [] t12086 = true := by
  dsimp only [t12086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28967_ok]
  decide +kernel
end Pure11L72
