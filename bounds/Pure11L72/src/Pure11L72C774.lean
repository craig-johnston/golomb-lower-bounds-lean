import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229329 : CertTree := (.conflictDup 1 4 7 10)
theorem t229329_ok : checkTreeNode 11 72 17 [1,9,4,8,7,11,6,16,3,2] [] [] t229329 = true := by
  decide +kernel
def t229328 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t229328_ok : checkTreeNode 11 72 17 [1,9,4,8,7,11,6,0,3,2] [16] [] t229328 = true := by
  decide +kernel
def t227331 : CertTree := (.branch false t229328 [(7,t229329)])
theorem t227331_ok : checkTreeNode 11 72 16 [1,9,4,8,7,11,6,0,3,2] [] [] t227331 = true := by
  dsimp only [t227331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229328_ok,t229329_ok]
  decide +kernel
def t227330 : CertTree := (.conflictDup 2 4 7 9)
theorem t227330_ok : checkTreeNode 11 72 16 [1,8,4,14,7,10,6,15,3,2] [11] [] t227330 = true := by
  decide +kernel
def t227329 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227329_ok : checkTreeNode 11 72 16 [1,8,4,14,7,10,6,0,3,2] [15,11] [] t227329 = true := by
  decide +kernel
def t227328 : CertTree := (.conflictDup 0 4 7 10)
theorem t227328_ok : checkTreeNode 11 72 16 [1,8,4,7,14,10,6,15,3,2] [] [] t227328 = true := by
  decide +kernel
def t227327 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t227327_ok : checkTreeNode 11 72 16 [1,8,4,7,14,10,6,0,3,2] [15] [] t227327 = true := by
  decide +kernel
def t227326 : CertTree := (.conflictDup 1 4 7 10)
theorem t227326_ok : checkTreeNode 11 72 16 [1,7,4,9,14,10,6,15,3,2] [] [] t227326 = true := by
  decide +kernel
def t227325 : CertTree := (.dual 1 [] [])
theorem t227325_ok : checkTreeNode 11 72 16 [1,7,4,9,14,10,6,0,3,2] [15] [] t227325 = true := by
  decide +kernel
def t223652 : CertTree := (.advance 3 5 t227331)
theorem t223652_ok : checkTreeNode 11 72 15 [1,9,4,8,7,11,6,0,3,2] [] [] t223652 = true := by
  dsimp only [t223652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227331_ok]
  decide +kernel
def t223651 : CertTree := (.conflictDup 4 6 7 9)
theorem t223651_ok : checkTreeNode 11 72 15 [1,8,4,0,7,10,6,14,3,2] [11] [] t223651 = true := by
  decide +kernel
def t223650 : CertTree := (.branch false t227329 [(7,t227330)])
theorem t223650_ok : checkTreeNode 11 72 15 [1,8,4,14,7,10,6,0,3,2] [11] [] t223650 = true := by
  dsimp only [t223650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227329_ok,t227330_ok]
  decide +kernel
def t223649 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223649_ok : checkTreeNode 11 72 15 [1,8,4,0,7,10,6,0,3,2] [14,11] [] t223649 = true := by
  decide +kernel
def t223648 : CertTree := (.conflictDup 1 4 7 10)
theorem t223648_ok : checkTreeNode 11 72 15 [1,8,4,7,0,10,6,14,3,2] [] [] t223648 = true := by
  decide +kernel
def t223647 : CertTree := (.branch false t227327 [(7,t227328)])
theorem t223647_ok : checkTreeNode 11 72 15 [1,8,4,7,14,10,6,0,3,2] [] [] t223647 = true := by
  dsimp only [t223647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227327_ok,t227328_ok]
  decide +kernel
def t223646 : CertTree := (.dual 2 [(1,p 0x9420294a)] [])
theorem t223646_ok : checkTreeNode 11 72 15 [1,8,4,7,0,10,6,0,3,2] [14] [] t223646 = true := by
  decide +kernel
def t223645 : CertTree := (.conflictDup 1 4 7 10)
theorem t223645_ok : checkTreeNode 11 72 15 [1,8,4,7,10,0,6,14,3,2] [] [] t223645 = true := by
  decide +kernel
def t223644 : CertTree := (.conflictDup 0 4 5 7)
theorem t223644_ok : checkTreeNode 11 72 15 [1,8,4,7,10,14,6,0,3,2] [] [] t223644 = true := by
  decide +kernel
def t223643 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t223643_ok : checkTreeNode 11 72 15 [1,8,4,7,10,0,6,0,3,2] [14] [] t223643 = true := by
  decide +kernel
def t223642 : CertTree := (.conflictDup 4 6 7 10)
theorem t223642_ok : checkTreeNode 11 72 15 [1,7,4,0,9,10,6,14,3,2] [13] [] t223642 = true := by
  decide +kernel
def t223641 : CertTree := (.conflictDup 1 4 4 7)
theorem t223641_ok : checkTreeNode 11 72 15 [1,7,4,14,9,10,6,0,3,2] [13] [] t223641 = true := by
  decide +kernel
def t223640 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223640_ok : checkTreeNode 11 72 15 [1,7,4,0,9,10,6,0,3,2] [14,13] [] t223640 = true := by
  decide +kernel
def t223639 : CertTree := (.conflictDup 1 4 6 8)
theorem t223639_ok : checkTreeNode 11 72 15 [1,7,4,9,0,10,6,14,3,2] [] [] t223639 = true := by
  decide +kernel
def t223638 : CertTree := (.branch false t227325 [(7,t227326)])
theorem t223638_ok : checkTreeNode 11 72 15 [1,7,4,9,14,10,6,0,3,2] [] [] t223638 = true := by
  dsimp only [t223638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227325_ok,t227326_ok]
  decide +kernel
def t223637 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t223637_ok : checkTreeNode 11 72 15 [1,7,4,9,0,10,6,0,3,2] [14] [] t223637 = true := by
  decide +kernel
def t223636 : CertTree := (.conflictDup 3 5 7 10)
theorem t223636_ok : checkTreeNode 11 72 15 [1,7,4,9,10,0,6,14,3,2] [] [] t223636 = true := by
  decide +kernel
def t223635 : CertTree := (.conflictDup 1 4 5 7)
theorem t223635_ok : checkTreeNode 11 72 15 [1,7,4,9,10,14,6,0,3,2] [] [] t223635 = true := by
  decide +kernel
def t223634 : CertTree := (.dual 1 [] [])
theorem t223634_ok : checkTreeNode 11 72 15 [1,7,4,9,10,0,6,0,3,2] [14] [] t223634 = true := by
  decide +kernel
def t214805 : CertTree := (.conflictDup 4 6 7 10)
theorem t214805_ok : checkTreeNode 11 72 14 [1,8,12,4,11,7,10,13,3,2] [6] [] t214805 = true := by
  decide +kernel
def t214804 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t214804_ok : checkTreeNode 11 72 14 [1,8,12,4,11,7,10,0,3,2] [13,6] [] t214804 = true := by
  decide +kernel
def t214803 : CertTree := (.conflictDup 3 5 6 10)
theorem t214803_ok : checkTreeNode 11 72 14 [1,0,4,8,13,7,10,6,3,2] [] [] t214803 = true := by
  decide +kernel
def t214802 : CertTree := (.conflictDup 0 4 5 9)
theorem t214802_ok : checkTreeNode 11 72 14 [1,13,4,8,0,7,10,6,3,2] [] [] t214802 = true := by
  decide +kernel
def t214801 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t214801_ok : checkTreeNode 11 72 14 [1,0,4,8,0,7,10,6,3,2] [13] [] t214801 = true := by
  decide +kernel
def t214800 : CertTree := (.conflictDup 2 5 6 9)
theorem t214800_ok : checkTreeNode 11 72 14 [1,0,4,8,10,7,13,6,3,2] [] [] t214800 = true := by
  decide +kernel
def t214799 : CertTree := (.conflictDup 1 3 4 6)
theorem t214799_ok : checkTreeNode 11 72 14 [1,13,4,8,10,7,0,6,3,2] [] [] t214799 = true := by
  decide +kernel
def t214798 : CertTree := (.dual 6 [(1,p 0x1520e6122082)] [])
theorem t214798_ok : checkTreeNode 11 72 14 [1,0,4,8,10,7,0,6,3,2] [13] [] t214798 = true := by
  decide +kernel
def t214797 : CertTree := (.conflictDup 2 5 6 8)
theorem t214797_ok : checkTreeNode 11 72 14 [1,0,4,8,7,10,13,6,3,2] [] [] t214797 = true := by
  decide +kernel
def t214796 : CertTree := (.conflictDup 1 3 4 6)
theorem t214796_ok : checkTreeNode 11 72 14 [1,13,4,8,7,10,0,6,3,2] [] [] t214796 = true := by
  decide +kernel
def t214795 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t214795_ok : checkTreeNode 11 72 14 [1,0,4,8,7,10,0,6,3,2] [13] [] t214795 = true := by
  decide +kernel
def t214794 : CertTree := (.advance 0 3 t223652)
theorem t214794_ok : checkTreeNode 11 72 14 [1,9,4,8,7,11,6,0,3,2] [] [] t214794 = true := by
  dsimp only [t214794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223652_ok]
  decide +kernel
def t214793 : CertTree := (.branch false t223649 [(3,t223650),(7,t223651)])
theorem t214793_ok : checkTreeNode 11 72 14 [1,8,4,0,7,10,6,0,3,2] [11] [] t214793 = true := by
  dsimp only [t214793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223649_ok,t223650_ok,t223651_ok]
  decide +kernel
def t214792 : CertTree := (.branch false t223646 [(4,t223647),(7,t223648)])
theorem t214792_ok : checkTreeNode 11 72 14 [1,8,4,7,0,10,6,0,3,2] [] [] t214792 = true := by
  dsimp only [t214792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223646_ok,t223647_ok,t223648_ok]
  decide +kernel
def t214791 : CertTree := (.branch false t223643 [(5,t223644),(7,t223645)])
theorem t214791_ok : checkTreeNode 11 72 14 [1,8,4,7,10,0,6,0,3,2] [] [] t214791 = true := by
  dsimp only [t214791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223643_ok,t223644_ok,t223645_ok]
  decide +kernel
def t214790 : CertTree := (.conflictDup 4 6 6 8)
theorem t214790_ok : checkTreeNode 11 72 14 [1,7,4,0,10,9,6,13,3,2] [] [] t214790 = true := by
  decide +kernel
def t214789 : CertTree := (.conflictDup 0 4 4 7)
theorem t214789_ok : checkTreeNode 11 72 14 [1,7,4,13,10,9,6,0,3,2] [] [] t214789 = true := by
  decide +kernel
def t214788 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t214788_ok : checkTreeNode 11 72 14 [1,7,4,0,10,9,6,0,3,2] [13] [] t214788 = true := by
  decide +kernel
def t214787 : CertTree := (.conflictDup 0 4 6 9)
theorem t214787_ok : checkTreeNode 11 72 14 [1,7,4,10,0,9,6,13,3,2] [] [] t214787 = true := by
  decide +kernel
def t214786 : CertTree := (.conflictDup 0 4 4 6)
theorem t214786_ok : checkTreeNode 11 72 14 [1,7,4,10,13,9,6,0,3,2] [] [] t214786 = true := by
  decide +kernel
def t214785 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t214785_ok : checkTreeNode 11 72 14 [1,7,4,10,0,9,6,0,3,2] [13] [] t214785 = true := by
  decide +kernel
def t214784 : CertTree := (.conflictDup 5 7 7 9)
theorem t214784_ok : checkTreeNode 11 72 14 [1,7,4,0,9,10,6,13,3,2] [] [] t214784 = true := by
  decide +kernel
def t214783 : CertTree := (.conflictDup 0 4 4 7)
theorem t214783_ok : checkTreeNode 11 72 14 [1,7,4,13,9,10,6,0,3,2] [] [] t214783 = true := by
  decide +kernel
def t214782 : CertTree := (.branch false t223640 [(3,t223641),(7,t223642)])
theorem t214782_ok : checkTreeNode 11 72 14 [1,7,4,0,9,10,6,0,3,2] [13] [] t214782 = true := by
  dsimp only [t214782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223640_ok,t223641_ok,t223642_ok]
  decide +kernel
def t214781 : CertTree := (.conflictDup 0 4 6 9)
theorem t214781_ok : checkTreeNode 11 72 14 [1,7,4,10,9,0,6,13,3,2] [] [] t214781 = true := by
  decide +kernel
def t214780 : CertTree := (.conflictDup 3 5 5 7)
theorem t214780_ok : checkTreeNode 11 72 14 [1,7,4,10,9,13,6,0,3,2] [] [] t214780 = true := by
  decide +kernel
def t214779 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214779_ok : checkTreeNode 11 72 14 [1,7,4,10,9,0,6,0,3,2] [13] [] t214779 = true := by
  decide +kernel
def t214778 : CertTree := (.branch false t223637 [(4,t223638),(7,t223639)])
theorem t214778_ok : checkTreeNode 11 72 14 [1,7,4,9,0,10,6,0,3,2] [] [] t214778 = true := by
  dsimp only [t214778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223637_ok,t223638_ok,t223639_ok]
  decide +kernel
def t214777 : CertTree := (.branch false t223634 [(5,t223635),(7,t223636)])
theorem t214777_ok : checkTreeNode 11 72 14 [1,7,4,9,10,0,6,0,3,2] [] [] t214777 = true := by
  dsimp only [t214777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223634_ok,t223635_ok,t223636_ok]
  decide +kernel
def t196701 : CertTree := (.conflictDup 5 7 7 10)
theorem t196701_ok : checkTreeNode 11 72 13 [1,8,0,4,11,7,10,12,3,2] [6] [] t196701 = true := by
  decide +kernel
def t196700 : CertTree := (.branch false t214804 [(7,t214805)])
theorem t196700_ok : checkTreeNode 11 72 13 [1,8,12,4,11,7,10,0,3,2] [6] [] t196700 = true := by
  dsimp only [t196700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214804_ok,t214805_ok]
  decide +kernel
def t196699 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196699_ok : checkTreeNode 11 72 13 [1,8,0,4,11,7,10,0,3,2] [12,6] [] t196699 = true := by
  decide +kernel
def t196698 : CertTree := (.conflictDup 2 4 6 8)
theorem t196698_ok : checkTreeNode 11 72 13 [1,0,4,12,8,7,10,6,3,2] [] [] t196698 = true := by
  decide +kernel
def t196697 : CertTree := (.conflictDup 1 3 6 8)
theorem t196697_ok : checkTreeNode 11 72 13 [1,12,4,0,8,7,10,6,3,2] [] [] t196697 = true := by
  decide +kernel
def t196696 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t196696_ok : checkTreeNode 11 72 13 [1,0,4,0,8,7,10,6,3,2] [12] [] t196696 = true := by
  decide +kernel
def t196695 : CertTree := (.conflictDup 3 5 6 8)
theorem t196695_ok : checkTreeNode 11 72 13 [1,0,4,10,8,7,12,6,3,2] [] [] t196695 = true := by
  decide +kernel
def t196694 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t196694_ok : checkTreeNode 11 72 13 [1,12,4,10,8,7,0,6,3,2] [] [] t196694 = true := by
  decide +kernel
def t196693 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196693_ok : checkTreeNode 11 72 13 [1,0,4,10,8,7,0,6,3,2] [12] [] t196693 = true := by
  decide +kernel
def t196692 : CertTree := (.branch false t214801 [(1,t214802),(4,t214803)])
theorem t196692_ok : checkTreeNode 11 72 13 [1,0,4,8,0,7,10,6,3,2] [] [] t196692 = true := by
  dsimp only [t196692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214801_ok,t214802_ok,t214803_ok]
  decide +kernel
def t196691 : CertTree := (.branch false t214798 [(1,t214799),(6,t214800)])
theorem t196691_ok : checkTreeNode 11 72 13 [1,0,4,8,10,7,0,6,3,2] [] [] t196691 = true := by
  dsimp only [t196691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214798_ok,t214799_ok,t214800_ok]
  decide +kernel
def t196690 : CertTree := (.conflictDup 3 5 6 9)
theorem t196690_ok : checkTreeNode 11 72 13 [1,0,4,12,7,8,10,6,3,2] [] [] t196690 = true := by
  decide +kernel
def t196689 : CertTree := (.conflictDup 1 3 6 8)
theorem t196689_ok : checkTreeNode 11 72 13 [1,12,4,0,7,8,10,6,3,2] [] [] t196689 = true := by
  decide +kernel
def t196688 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t196688_ok : checkTreeNode 11 72 13 [1,0,4,0,7,8,10,6,3,2] [12] [] t196688 = true := by
  decide +kernel
def t196687 : CertTree := (.conflictDup 2 5 6 9)
theorem t196687_ok : checkTreeNode 11 72 13 [1,0,4,10,7,8,12,6,3,2] [] [] t196687 = true := by
  decide +kernel
def t196686 : CertTree := (.conflictDup 0 3 3 5)
theorem t196686_ok : checkTreeNode 11 72 13 [1,12,4,10,7,8,0,6,3,2] [] [] t196686 = true := by
  decide +kernel
def t196685 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196685_ok : checkTreeNode 11 72 13 [1,0,4,10,7,8,0,6,3,2] [12] [] t196685 = true := by
  decide +kernel
def t196684 : CertTree := (.branch false t214795 [(1,t214796),(6,t214797)])
theorem t196684_ok : checkTreeNode 11 72 13 [1,0,4,8,7,10,0,6,3,2] [] [] t196684 = true := by
  dsimp only [t196684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214795_ok,t214796_ok,t214797_ok]
  decide +kernel
def t196683 : CertTree := (.advance 1 3 t214794)
theorem t196683_ok : checkTreeNode 11 72 13 [1,9,4,8,7,11,6,0,3,2] [] [] t196683 = true := by
  dsimp only [t196683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214794_ok]
  decide +kernel
def t196682 : CertTree := (.advance 0 3 t214793)
theorem t196682_ok : checkTreeNode 11 72 13 [1,8,4,0,7,10,6,0,3,2] [11] [] t196682 = true := by
  dsimp only [t196682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214793_ok]
  decide +kernel
def t196681 : CertTree := (.conflictDup 3 5 7 9)
theorem t196681_ok : checkTreeNode 11 72 13 [1,9,4,7,8,0,6,12,3,2] [] [] t196681 = true := by
  decide +kernel
def t196680 : CertTree := (.conflictDup 1 4 4 6)
theorem t196680_ok : checkTreeNode 11 72 13 [1,9,4,7,8,12,6,0,3,2] [] [] t196680 = true := by
  decide +kernel
def t196679 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196679_ok : checkTreeNode 11 72 13 [1,9,4,7,8,0,6,0,3,2] [12] [] t196679 = true := by
  decide +kernel
def t196678 : CertTree := (.advance 0 3 t214792)
theorem t196678_ok : checkTreeNode 11 72 13 [1,8,4,7,0,10,6,0,3,2] [] [] t196678 = true := by
  dsimp only [t196678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214792_ok]
  decide +kernel
def t196677 : CertTree := (.advance 0 3 t214791)
theorem t196677_ok : checkTreeNode 11 72 13 [1,8,4,7,10,0,6,0,3,2] [] [] t196677 = true := by
  dsimp only [t196677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214791_ok]
  decide +kernel
def t196676 : CertTree := (.branch false t214788 [(3,t214789),(7,t214790)])
theorem t196676_ok : checkTreeNode 11 72 13 [1,7,4,0,10,9,6,0,3,2] [] [] t196676 = true := by
  dsimp only [t196676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214788_ok,t214789_ok,t214790_ok]
  decide +kernel
def t196675 : CertTree := (.branch false t214785 [(4,t214786),(7,t214787)])
theorem t196675_ok : checkTreeNode 11 72 13 [1,7,4,10,0,9,6,0,3,2] [] [] t196675 = true := by
  dsimp only [t196675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214785_ok,t214786_ok,t214787_ok]
  decide +kernel
def t196674 : CertTree := (.branch false t214782 [(3,t214783),(7,t214784)])
theorem t196674_ok : checkTreeNode 11 72 13 [1,7,4,0,9,10,6,0,3,2] [] [] t196674 = true := by
  dsimp only [t196674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214782_ok,t214783_ok,t214784_ok]
  decide +kernel
def t196673 : CertTree := (.branch false t214779 [(5,t214780),(7,t214781)])
theorem t196673_ok : checkTreeNode 11 72 13 [1,7,4,10,9,0,6,0,3,2] [] [] t196673 = true := by
  dsimp only [t196673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214779_ok,t214780_ok,t214781_ok]
  decide +kernel
def t196672 : CertTree := (.advance 2 4 t214778)
theorem t196672_ok : checkTreeNode 11 72 13 [1,7,4,9,0,10,6,0,3,2] [] [] t196672 = true := by
  dsimp only [t196672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214778_ok]
  decide +kernel
def t196671 : CertTree := (.advance 2 4 t214777)
theorem t196671_ok : checkTreeNode 11 72 13 [1,7,4,9,10,0,6,0,3,2] [] [] t196671 = true := by
  dsimp only [t196671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214777_ok]
  decide +kernel
def t168327 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t168327_ok : checkTreeNode 11 72 12 [1,8,0,4,0,7,10,11,3,2] [6] [] t168327 = true := by
  decide +kernel
def t168326 : CertTree := (.branch false t196699 [(2,t196700),(7,t196701)])
theorem t168326_ok : checkTreeNode 11 72 12 [1,8,0,4,11,7,10,0,3,2] [6] [] t168326 = true := by
  dsimp only [t168326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196699_ok,t196700_ok,t196701_ok]
  decide +kernel
def t168325 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t168325_ok : checkTreeNode 11 72 12 [1,8,11,4,0,7,10,0,3,2] [6] [] t168325 = true := by
  decide +kernel
def t168324 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168324_ok : checkTreeNode 11 72 12 [1,8,0,4,0,7,10,0,3,2] [11,6] [] t168324 = true := by
  decide +kernel
def t168323 : CertTree := (.branch false t196696 [(1,t196697),(3,t196698)])
theorem t168323_ok : checkTreeNode 11 72 12 [1,0,4,0,8,7,10,6,3,2] [] [] t168323 = true := by
  dsimp only [t168323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196696_ok,t196697_ok,t196698_ok]
  decide +kernel
def t168322 : CertTree := (.branch false t196693 [(1,t196694),(6,t196695)])
theorem t168322_ok : checkTreeNode 11 72 12 [1,0,4,10,8,7,0,6,3,2] [] [] t168322 = true := by
  dsimp only [t168322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196693_ok,t196694_ok,t196695_ok]
  decide +kernel
def t168321 : CertTree := (.advance 2 4 t196692)
theorem t168321_ok : checkTreeNode 11 72 12 [1,0,4,8,0,7,10,6,3,2] [] [] t168321 = true := by
  dsimp only [t168321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196692_ok]
  decide +kernel
def t168320 : CertTree := (.advance 2 4 t196691)
theorem t168320_ok : checkTreeNode 11 72 12 [1,0,4,8,10,7,0,6,3,2] [] [] t168320 = true := by
  dsimp only [t168320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196691_ok]
  decide +kernel
def t168319 : CertTree := (.branch false t196688 [(1,t196689),(3,t196690)])
theorem t168319_ok : checkTreeNode 11 72 12 [1,0,4,0,7,8,10,6,3,2] [] [] t168319 = true := by
  dsimp only [t168319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196688_ok,t196689_ok,t196690_ok]
  decide +kernel
def t168318 : CertTree := (.branch false t196685 [(1,t196686),(6,t196687)])
theorem t168318_ok : checkTreeNode 11 72 12 [1,0,4,10,7,8,0,6,3,2] [] [] t168318 = true := by
  dsimp only [t168318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196685_ok,t196686_ok,t196687_ok]
  decide +kernel
def t168317 : CertTree := (.advance 2 4 t196684)
theorem t168317_ok : checkTreeNode 11 72 12 [1,0,4,8,7,10,0,6,3,2] [] [] t168317 = true := by
  dsimp only [t168317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196684_ok]
  decide +kernel
def t168316 : CertTree := (.conflictDup 0 3 7 9)
theorem t168316_ok : checkTreeNode 11 72 12 [1,9,4,8,7,0,6,11,3,2] [] [] t168316 = true := by
  decide +kernel
def t168315 : CertTree := (.advance 2 4 t196683)
theorem t168315_ok : checkTreeNode 11 72 12 [1,9,4,8,7,11,6,0,3,2] [] [] t168315 = true := by
  dsimp only [t168315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196683_ok]
  decide +kernel
def t168314 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t168314_ok : checkTreeNode 11 72 12 [1,9,4,8,7,0,6,0,3,2] [11] [] t168314 = true := by
  decide +kernel
def t168313 : CertTree := (.conflictDup 5 7 7 10)
theorem t168313_ok : checkTreeNode 11 72 12 [1,8,4,0,7,10,6,11,3,2] [] [] t168313 = true := by
  decide +kernel
def t168312 : CertTree := (.conflictDup 1 4 4 7)
theorem t168312_ok : checkTreeNode 11 72 12 [1,8,4,11,7,10,6,0,3,2] [] [] t168312 = true := by
  decide +kernel
def t168311 : CertTree := (.advance 1 3 t196682)
theorem t168311_ok : checkTreeNode 11 72 12 [1,8,4,0,7,10,6,0,3,2] [11] [] t168311 = true := by
  dsimp only [t168311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196682_ok]
  decide +kernel
def t168310 : CertTree := (.conflictDup 2 4 7 9)
theorem t168310_ok : checkTreeNode 11 72 12 [1,8,4,10,7,0,6,11,3,2] [] [] t168310 = true := by
  decide +kernel
def t168309 : CertTree := (.conflictDup 3 5 5 7)
theorem t168309_ok : checkTreeNode 11 72 12 [1,8,4,10,7,11,6,0,3,2] [] [] t168309 = true := by
  decide +kernel
def t168308 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t168308_ok : checkTreeNode 11 72 12 [1,8,4,10,7,0,6,0,3,2] [11] [] t168308 = true := by
  decide +kernel
def t168307 : CertTree := (.branch false t196679 [(5,t196680),(7,t196681)])
theorem t168307_ok : checkTreeNode 11 72 12 [1,9,4,7,8,0,6,0,3,2] [] [] t168307 = true := by
  dsimp only [t168307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196679_ok,t196680_ok,t196681_ok]
  decide +kernel
def t168306 : CertTree := (.advance 1 3 t196678)
theorem t168306_ok : checkTreeNode 11 72 12 [1,8,4,7,0,10,6,0,3,2] [] [] t168306 = true := by
  dsimp only [t168306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196678_ok]
  decide +kernel
def t168305 : CertTree := (.advance 1 3 t196677)
theorem t168305_ok : checkTreeNode 11 72 12 [1,8,4,7,10,0,6,0,3,2] [] [] t168305 = true := by
  dsimp only [t168305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196677_ok]
  decide +kernel
def t168304 : CertTree := (.advance 0 3 t196676)
theorem t168304_ok : checkTreeNode 11 72 12 [1,7,4,0,10,9,6,0,3,2] [] [] t168304 = true := by
  dsimp only [t168304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196676_ok]
  decide +kernel
def t168303 : CertTree := (.advance 0 3 t196675)
theorem t168303_ok : checkTreeNode 11 72 12 [1,7,4,10,0,9,6,0,3,2] [] [] t168303 = true := by
  dsimp only [t168303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196675_ok]
  decide +kernel
def t168302 : CertTree := (.advance 0 3 t196674)
theorem t168302_ok : checkTreeNode 11 72 12 [1,7,4,0,9,10,6,0,3,2] [] [] t168302 = true := by
  dsimp only [t168302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196674_ok]
  decide +kernel
def t168301 : CertTree := (.advance 0 3 t196673)
theorem t168301_ok : checkTreeNode 11 72 12 [1,7,4,10,9,0,6,0,3,2] [] [] t168301 = true := by
  dsimp only [t168301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196673_ok]
  decide +kernel
def t168300 : CertTree := (.advance 0 3 t196672)
theorem t168300_ok : checkTreeNode 11 72 12 [1,7,4,9,0,10,6,0,3,2] [] [] t168300 = true := by
  dsimp only [t168300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196672_ok]
  decide +kernel
def t168299 : CertTree := (.advance 0 3 t196671)
theorem t168299_ok : checkTreeNode 11 72 12 [1,7,4,9,10,0,6,0,3,2] [] [] t168299 = true := by
  dsimp only [t168299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196671_ok]
  decide +kernel
def t131848 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t131848_ok : checkTreeNode 11 72 11 [1,8,0,4,0,7,0,10,3,2] [6] [] t131848 = true := by
  decide +kernel
def t131847 : CertTree := (.branch false t168324 [(2,t168325),(4,t168326),(7,t168327)])
theorem t131847_ok : checkTreeNode 11 72 11 [1,8,0,4,0,7,10,0,3,2] [6] [] t131847 = true := by
  dsimp only [t131847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168324_ok,t168325_ok,t168326_ok,t168327_ok]
  decide +kernel
def t131846 : CertTree := (.dual 10000 [(1667,p 0xa9e39cc24318818c2),(1666,p 0x153c739820c6)] [])
theorem t131846_ok : checkTreeNode 11 72 11 [1,8,0,4,10,7,0,0,3,2] [6] [] t131846 = true := by
  decide +kernel
def t131845 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131845_ok : checkTreeNode 11 72 11 [1,8,10,4,0,7,0,0,3,2] [6] [] t131845 = true := by
  decide +kernel
def t131844 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t131844_ok : checkTreeNode 11 72 11 [1,8,0,4,0,7,0,0,3,2] [10,6] [] t131844 = true := by
  decide +kernel
def t131843 : CertTree := (.conflictDup 4 6 6 10)
theorem t131843_ok : checkTreeNode 11 72 11 [1,0,4,0,8,10,7,6,3,2] [] [] t131843 = true := by
  decide +kernel
def t131842 : CertTree := (.conflictDup 3 5 6 10)
theorem t131842_ok : checkTreeNode 11 72 11 [1,0,4,10,8,0,7,6,3,2] [] [] t131842 = true := by
  decide +kernel
def t131841 : CertTree := (.conflictDup 0 2 7 10)
theorem t131841_ok : checkTreeNode 11 72 11 [1,10,4,0,8,0,7,6,3,2] [] [] t131841 = true := by
  decide +kernel
def t131840 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t131840_ok : checkTreeNode 11 72 11 [1,0,4,0,8,0,7,6,3,2] [10] [] t131840 = true := by
  decide +kernel
def t131839 : CertTree := (.advance 7 10 t168323)
theorem t131839_ok : checkTreeNode 11 72 11 [1,0,4,0,8,7,10,6,3,2] [] [] t131839 = true := by
  dsimp only [t131839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168323_ok]
  decide +kernel
def t131838 : CertTree := (.advance 7 10 t168322)
theorem t131838_ok : checkTreeNode 11 72 11 [1,0,4,10,8,7,0,6,3,2] [] [] t131838 = true := by
  dsimp only [t131838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168322_ok]
  decide +kernel
def t131837 : CertTree := (.conflictDup 0 2 7 10)
theorem t131837_ok : checkTreeNode 11 72 11 [1,10,4,0,8,7,0,6,3,2] [] [] t131837 = true := by
  decide +kernel
def t131836 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x10738b10830e1882)] [])
theorem t131836_ok : checkTreeNode 11 72 11 [1,0,4,0,8,7,0,6,3,2] [10] [] t131836 = true := by
  decide +kernel
def t131835 : CertTree := (.advance 7 10 t168321)
theorem t131835_ok : checkTreeNode 11 72 11 [1,0,4,8,0,7,10,6,3,2] [] [] t131835 = true := by
  dsimp only [t131835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168321_ok]
  decide +kernel
def t131834 : CertTree := (.advance 7 10 t168320)
theorem t131834_ok : checkTreeNode 11 72 11 [1,0,4,8,10,7,0,6,3,2] [] [] t131834 = true := by
  dsimp only [t131834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168320_ok]
  decide +kernel
def t131833 : CertTree := (.conflictDup 0 2 7 10)
theorem t131833_ok : checkTreeNode 11 72 11 [1,10,4,8,0,7,0,6,3,2] [] [] t131833 = true := by
  decide +kernel
def t131832 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t131832_ok : checkTreeNode 11 72 11 [1,0,4,8,0,7,0,6,3,2] [10] [] t131832 = true := by
  decide +kernel
def t131831 : CertTree := (.conflictDup 4 6 6 9)
theorem t131831_ok : checkTreeNode 11 72 11 [1,0,4,0,7,10,8,6,3,2] [] [] t131831 = true := by
  decide +kernel
def t131830 : CertTree := (.conflictDup 3 5 6 9)
theorem t131830_ok : checkTreeNode 11 72 11 [1,0,4,10,7,0,8,6,3,2] [] [] t131830 = true := by
  decide +kernel
def t131829 : CertTree := (.conflictDup 0 2 7 10)
theorem t131829_ok : checkTreeNode 11 72 11 [1,10,4,0,7,0,8,6,3,2] [] [] t131829 = true := by
  decide +kernel
def t131828 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t131828_ok : checkTreeNode 11 72 11 [1,0,4,0,7,0,8,6,3,2] [10] [] t131828 = true := by
  decide +kernel
def t131827 : CertTree := (.advance 7 10 t168319)
theorem t131827_ok : checkTreeNode 11 72 11 [1,0,4,0,7,8,10,6,3,2] [] [] t131827 = true := by
  dsimp only [t131827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168319_ok]
  decide +kernel
def t131826 : CertTree := (.advance 7 10 t168318)
theorem t131826_ok : checkTreeNode 11 72 11 [1,0,4,10,7,8,0,6,3,2] [] [] t131826 = true := by
  dsimp only [t131826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168318_ok]
  decide +kernel
def t131825 : CertTree := (.conflictDup 0 2 7 10)
theorem t131825_ok : checkTreeNode 11 72 11 [1,10,4,0,7,8,0,6,3,2] [] [] t131825 = true := by
  decide +kernel
def t131824 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x10738b10830e1882)] [])
theorem t131824_ok : checkTreeNode 11 72 11 [1,0,4,0,7,8,0,6,3,2] [10] [] t131824 = true := by
  decide +kernel
def t131823 : CertTree := (.conflictDup 2 5 6 9)
theorem t131823_ok : checkTreeNode 11 72 11 [1,0,4,8,7,0,10,6,3,2] [] [] t131823 = true := by
  decide +kernel
def t131822 : CertTree := (.advance 7 10 t168317)
theorem t131822_ok : checkTreeNode 11 72 11 [1,0,4,8,7,10,0,6,3,2] [] [] t131822 = true := by
  dsimp only [t131822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168317_ok]
  decide +kernel
def t131821 : CertTree := (.conflictDup 0 2 7 10)
theorem t131821_ok : checkTreeNode 11 72 11 [1,10,4,8,7,0,0,6,3,2] [] [] t131821 = true := by
  decide +kernel
def t131820 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t131820_ok : checkTreeNode 11 72 11 [1,0,4,8,7,0,0,6,3,2] [10] [] t131820 = true := by
  decide +kernel
def t131819 : CertTree := (.conflictDup 4 6 7 10)
theorem t131819_ok : checkTreeNode 11 72 11 [1,0,4,0,8,7,6,10,3,2] [9] [] t131819 = true := by
  decide +kernel
def t131818 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t131818_ok : checkTreeNode 11 72 11 [1,0,4,10,8,7,6,0,3,2] [9] [] t131818 = true := by
  decide +kernel
def t131817 : CertTree := (.conflictDup 0 3 4 6)
theorem t131817_ok : checkTreeNode 11 72 11 [1,10,4,0,8,7,6,0,3,2] [9] [] t131817 = true := by
  decide +kernel
def t131816 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131816_ok : checkTreeNode 11 72 11 [1,0,4,0,8,7,6,0,3,2] [10,9] [] t131816 = true := by
  decide +kernel
def t131815 : CertTree := (.conflictDup 5 7 7 9)
theorem t131815_ok : checkTreeNode 11 72 11 [1,0,4,8,9,7,6,10,3,2] [] [] t131815 = true := by
  decide +kernel
def t131814 : CertTree := (.conflictDup 1 4 4 7)
theorem t131814_ok : checkTreeNode 11 72 11 [1,10,4,8,9,7,6,0,3,2] [] [] t131814 = true := by
  decide +kernel
def t131813 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131813_ok : checkTreeNode 11 72 11 [1,0,4,8,9,7,6,0,3,2] [10] [] t131813 = true := by
  decide +kernel
def t131812 : CertTree := (.conflictDup 5 7 7 9)
theorem t131812_ok : checkTreeNode 11 72 11 [1,0,4,0,9,7,6,10,3,2] [8] [] t131812 = true := by
  decide +kernel
def t131811 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t131811_ok : checkTreeNode 11 72 11 [1,0,4,10,9,7,6,0,3,2] [8] [] t131811 = true := by
  decide +kernel
def t131810 : CertTree := (.dual 5 [(1,p 0x152107162106),(1,p 0x2108122106)] [])
theorem t131810_ok : checkTreeNode 11 72 11 [1,10,4,0,9,7,6,0,3,2] [8] [] t131810 = true := by
  decide +kernel
def t131809 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131809_ok : checkTreeNode 11 72 11 [1,0,4,0,9,7,6,0,3,2] [10,8] [] t131809 = true := by
  decide +kernel
def t131808 : CertTree := (.conflictDup 4 6 7 10)
theorem t131808_ok : checkTreeNode 11 72 11 [1,0,4,9,7,8,6,10,3,2] [] [] t131808 = true := by
  decide +kernel
def t131807 : CertTree := (.conflictDup 1 3 5 7)
theorem t131807_ok : checkTreeNode 11 72 11 [1,10,4,9,7,8,6,0,3,2] [] [] t131807 = true := by
  decide +kernel
def t131806 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131806_ok : checkTreeNode 11 72 11 [1,0,4,9,7,8,6,0,3,2] [10] [] t131806 = true := by
  decide +kernel
def t131805 : CertTree := (.conflictDup 4 6 7 10)
theorem t131805_ok : checkTreeNode 11 72 11 [1,0,4,0,7,8,6,10,3,2] [9] [] t131805 = true := by
  decide +kernel
def t131804 : CertTree := (.conflictDup 2 4 5 7)
theorem t131804_ok : checkTreeNode 11 72 11 [1,0,4,10,7,8,6,0,3,2] [9] [] t131804 = true := by
  decide +kernel
def t131803 : CertTree := (.conflictDup 1 3 5 7)
theorem t131803_ok : checkTreeNode 11 72 11 [1,10,4,0,7,8,6,0,3,2] [9] [] t131803 = true := by
  decide +kernel
def t131802 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131802_ok : checkTreeNode 11 72 11 [1,0,4,0,7,8,6,0,3,2] [10,9] [] t131802 = true := by
  decide +kernel
def t131801 : CertTree := (.branch false t168314 [(5,t168315),(7,t168316)])
theorem t131801_ok : checkTreeNode 11 72 11 [1,9,4,8,7,0,6,0,3,2] [] [] t131801 = true := by
  dsimp only [t131801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168314_ok,t168315_ok,t168316_ok]
  decide +kernel
def t131800 : CertTree := (.conflictDup 0 3 7 9)
theorem t131800_ok : checkTreeNode 11 72 11 [1,8,4,0,7,0,6,10,3,2] [] [] t131800 = true := by
  decide +kernel
def t131799 : CertTree := (.branch false t168311 [(3,t168312),(7,t168313)])
theorem t131799_ok : checkTreeNode 11 72 11 [1,8,4,0,7,10,6,0,3,2] [] [] t131799 = true := by
  dsimp only [t131799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168311_ok,t168312_ok,t168313_ok]
  decide +kernel
def t131798 : CertTree := (.branch false t168308 [(5,t168309),(7,t168310)])
theorem t131798_ok : checkTreeNode 11 72 11 [1,8,4,10,7,0,6,0,3,2] [] [] t131798 = true := by
  dsimp only [t131798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168308_ok,t168309_ok,t168310_ok]
  decide +kernel
def t131797 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t131797_ok : checkTreeNode 11 72 11 [1,8,4,0,7,0,6,0,3,2] [10] [] t131797 = true := by
  decide +kernel
def t131796 : CertTree := (.conflictDup 5 7 7 10)
theorem t131796_ok : checkTreeNode 11 72 11 [1,0,4,0,7,9,6,10,3,2] [8] [] t131796 = true := by
  decide +kernel
def t131795 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t131795_ok : checkTreeNode 11 72 11 [1,0,4,10,7,9,6,0,3,2] [8] [] t131795 = true := by
  decide +kernel
def t131794 : CertTree := (.conflictDup 0 3 5 7)
theorem t131794_ok : checkTreeNode 11 72 11 [1,10,4,0,7,9,6,0,3,2] [8] [] t131794 = true := by
  decide +kernel
def t131793 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131793_ok : checkTreeNode 11 72 11 [1,0,4,0,7,9,6,0,3,2] [10,8] [] t131793 = true := by
  decide +kernel
def t131792 : CertTree := (.conflictDup 3 5 6 8)
theorem t131792_ok : checkTreeNode 11 72 11 [1,0,4,7,9,8,6,10,3,2] [] [] t131792 = true := by
  decide +kernel
def t131791 : CertTree := (.conflictDup 1 3 5 7)
theorem t131791_ok : checkTreeNode 11 72 11 [1,10,4,7,9,8,6,0,3,2] [] [] t131791 = true := by
  decide +kernel
def t131790 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131790_ok : checkTreeNode 11 72 11 [1,0,4,7,9,8,6,0,3,2] [10] [] t131790 = true := by
  decide +kernel
def t131789 : CertTree := (.advance 2 4 t168307)
theorem t131789_ok : checkTreeNode 11 72 11 [1,9,4,7,8,0,6,0,3,2] [] [] t131789 = true := by
  dsimp only [t131789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168307_ok]
  decide +kernel
def t131788 : CertTree := (.conflictDup 0 3 7 9)
theorem t131788_ok : checkTreeNode 11 72 11 [1,8,4,7,0,0,6,10,3,2] [] [] t131788 = true := by
  decide +kernel
def t131787 : CertTree := (.advance 2 4 t168306)
theorem t131787_ok : checkTreeNode 11 72 11 [1,8,4,7,0,10,6,0,3,2] [] [] t131787 = true := by
  dsimp only [t131787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168306_ok]
  decide +kernel
def t131786 : CertTree := (.advance 2 4 t168305)
theorem t131786_ok : checkTreeNode 11 72 11 [1,8,4,7,10,0,6,0,3,2] [] [] t131786 = true := by
  dsimp only [t131786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168305_ok]
  decide +kernel
def t131785 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t131785_ok : checkTreeNode 11 72 11 [1,8,4,7,0,0,6,0,3,2] [10] [] t131785 = true := by
  decide +kernel
def t131784 : CertTree := (.conflictDup 5 7 7 10)
theorem t131784_ok : checkTreeNode 11 72 11 [1,7,4,0,0,9,6,10,3,2] [] [] t131784 = true := by
  decide +kernel
def t131783 : CertTree := (.advance 1 3 t168304)
theorem t131783_ok : checkTreeNode 11 72 11 [1,7,4,0,10,9,6,0,3,2] [] [] t131783 = true := by
  dsimp only [t131783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168304_ok]
  decide +kernel
def t131782 : CertTree := (.advance 1 3 t168303)
theorem t131782_ok : checkTreeNode 11 72 11 [1,7,4,10,0,9,6,0,3,2] [] [] t131782 = true := by
  dsimp only [t131782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168303_ok]
  decide +kernel
def t131781 : CertTree := (.dual 10002 [(1667,p 0x54a41c6922106),(6666,p 0x162108)] [])
theorem t131781_ok : checkTreeNode 11 72 11 [1,7,4,0,0,9,6,0,3,2] [10] [] t131781 = true := by
  decide +kernel
def t131780 : CertTree := (.dual 2 [(2,p 0x63182108)] [])
theorem t131780_ok : checkTreeNode 11 72 11 [1,7,4,0,9,0,6,10,3,2] [] [] t131780 = true := by
  decide +kernel
def t131779 : CertTree := (.advance 1 3 t168302)
theorem t131779_ok : checkTreeNode 11 72 11 [1,7,4,0,9,10,6,0,3,2] [] [] t131779 = true := by
  dsimp only [t131779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168302_ok]
  decide +kernel
def t131778 : CertTree := (.advance 1 3 t168301)
theorem t131778_ok : checkTreeNode 11 72 11 [1,7,4,10,9,0,6,0,3,2] [] [] t131778 = true := by
  dsimp only [t131778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168301_ok]
  decide +kernel
def t131777 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t131777_ok : checkTreeNode 11 72 11 [1,7,4,0,9,0,6,0,3,2] [10] [] t131777 = true := by
  decide +kernel
def t131776 : CertTree := (.conflictDup 2 4 7 9)
theorem t131776_ok : checkTreeNode 11 72 11 [1,7,4,9,0,0,6,10,3,2] [] [] t131776 = true := by
  decide +kernel
def t131775 : CertTree := (.advance 1 3 t168300)
theorem t131775_ok : checkTreeNode 11 72 11 [1,7,4,9,0,10,6,0,3,2] [] [] t131775 = true := by
  dsimp only [t131775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168300_ok]
  decide +kernel
def t131774 : CertTree := (.advance 1 3 t168299)
theorem t131774_ok : checkTreeNode 11 72 11 [1,7,4,9,10,0,6,0,3,2] [] [] t131774 = true := by
  dsimp only [t131774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168299_ok]
  decide +kernel
def t131773 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t131773_ok : checkTreeNode 11 72 11 [1,7,4,9,0,0,6,0,3,2] [10] [] t131773 = true := by
  decide +kernel
def t92213 : CertTree := (.branch false t131844 [(2,t131845),(4,t131846),(6,t131847),(7,t131848)])
theorem t92213_ok : checkTreeNode 11 72 10 [1,8,0,4,0,7,0,0,3,2] [6] [] t92213 = true := by
  dsimp only [t92213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131844_ok,t131845_ok,t131846_ok,t131847_ok,t131848_ok]
  decide +kernel
def t92212 : CertTree := (.branch false t131840 [(1,t131841),(3,t131842),(5,t131843)])
theorem t92212_ok : checkTreeNode 11 72 10 [1,0,4,0,8,0,7,6,3,2] [] [] t92212 = true := by
  dsimp only [t92212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131840_ok,t131841_ok,t131842_ok,t131843_ok]
  decide +kernel
def t92211 : CertTree := (.branch false t131836 [(1,t131837),(3,t131838),(6,t131839)])
theorem t92211_ok : checkTreeNode 11 72 10 [1,0,4,0,8,7,0,6,3,2] [] [] t92211 = true := by
  dsimp only [t92211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131836_ok,t131837_ok,t131838_ok,t131839_ok]
  decide +kernel
def t92210 : CertTree := (.branch false t131832 [(1,t131833),(4,t131834),(6,t131835)])
theorem t92210_ok : checkTreeNode 11 72 10 [1,0,4,8,0,7,0,6,3,2] [] [] t92210 = true := by
  dsimp only [t92210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131832_ok,t131833_ok,t131834_ok,t131835_ok]
  decide +kernel
def t92209 : CertTree := (.branch false t131828 [(1,t131829),(3,t131830),(5,t131831)])
theorem t92209_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,8,6,3,2] [] [] t92209 = true := by
  dsimp only [t92209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131828_ok,t131829_ok,t131830_ok,t131831_ok]
  decide +kernel
def t92208 : CertTree := (.branch false t131824 [(1,t131825),(3,t131826),(6,t131827)])
theorem t92208_ok : checkTreeNode 11 72 10 [1,0,4,0,7,8,0,6,3,2] [] [] t92208 = true := by
  dsimp only [t92208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131824_ok,t131825_ok,t131826_ok,t131827_ok]
  decide +kernel
def t92207 : CertTree := (.branch false t131820 [(1,t131821),(5,t131822),(6,t131823)])
theorem t92207_ok : checkTreeNode 11 72 10 [1,0,4,8,7,0,0,6,3,2] [] [] t92207 = true := by
  dsimp only [t92207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131820_ok,t131821_ok,t131822_ok,t131823_ok]
  decide +kernel
def t92206 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t92206_ok : checkTreeNode 11 72 10 [1,0,4,0,8,9,6,7,3,2] [] [] t92206 = true := by
  decide +kernel
def t92205 : CertTree := (.conflictDup 2 4 6 8)
theorem t92205_ok : checkTreeNode 11 72 10 [1,0,4,9,8,0,6,7,3,2] [] [] t92205 = true := by
  decide +kernel
def t92204 : CertTree := (.conflictDup 0 2 7 9)
theorem t92204_ok : checkTreeNode 11 72 10 [1,9,4,0,8,0,6,7,3,2] [] [] t92204 = true := by
  decide +kernel
def t92203 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92203_ok : checkTreeNode 11 72 10 [1,0,4,0,8,0,6,7,3,2] [9] [] t92203 = true := by
  decide +kernel
def t92202 : CertTree := (.conflictDup 4 6 6 8)
theorem t92202_ok : checkTreeNode 11 72 10 [1,0,4,0,8,7,6,9,3,2] [] [] t92202 = true := by
  decide +kernel
def t92201 : CertTree := (.conflictDup 2 4 5 7)
theorem t92201_ok : checkTreeNode 11 72 10 [1,0,4,9,8,7,6,0,3,2] [] [] t92201 = true := by
  decide +kernel
def t92200 : CertTree := (.conflictDup 1 3 5 7)
theorem t92200_ok : checkTreeNode 11 72 10 [1,9,4,0,8,7,6,0,3,2] [] [] t92200 = true := by
  decide +kernel
def t92199 : CertTree := (.branch false t131816 [(1,t131817),(3,t131818),(7,t131819)])
theorem t92199_ok : checkTreeNode 11 72 10 [1,0,4,0,8,7,6,0,3,2] [9] [] t92199 = true := by
  dsimp only [t92199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131816_ok,t131817_ok,t131818_ok,t131819_ok]
  decide +kernel
def t92198 : CertTree := (.conflictDup 2 4 7 9)
theorem t92198_ok : checkTreeNode 11 72 10 [1,0,4,8,0,7,6,9,3,2] [] [] t92198 = true := by
  decide +kernel
def t92197 : CertTree := (.branch false t131813 [(1,t131814),(7,t131815)])
theorem t92197_ok : checkTreeNode 11 72 10 [1,0,4,8,9,7,6,0,3,2] [] [] t92197 = true := by
  dsimp only [t92197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131813_ok,t131814_ok,t131815_ok]
  decide +kernel
def t92196 : CertTree := (.conflictDup 1 3 5 7)
theorem t92196_ok : checkTreeNode 11 72 10 [1,9,4,8,0,7,6,0,3,2] [] [] t92196 = true := by
  decide +kernel
def t92195 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92195_ok : checkTreeNode 11 72 10 [1,0,4,8,0,7,6,0,3,2] [9] [] t92195 = true := by
  decide +kernel
def t92194 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t92194_ok : checkTreeNode 11 72 10 [1,0,4,0,0,7,6,9,3,2] [8] [] t92194 = true := by
  decide +kernel
def t92193 : CertTree := (.branch false t131809 [(1,t131810),(3,t131811),(7,t131812)])
theorem t92193_ok : checkTreeNode 11 72 10 [1,0,4,0,9,7,6,0,3,2] [8] [] t92193 = true := by
  dsimp only [t92193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131809_ok,t131810_ok,t131811_ok,t131812_ok]
  decide +kernel
def t92192 : CertTree := (.conflictDup 2 4 5 7)
theorem t92192_ok : checkTreeNode 11 72 10 [1,0,4,9,0,7,6,0,3,2] [8] [] t92192 = true := by
  decide +kernel
def t92191 : CertTree := (.conflictDup 1 3 5 7)
theorem t92191_ok : checkTreeNode 11 72 10 [1,9,4,0,0,7,6,0,3,2] [8] [] t92191 = true := by
  decide +kernel
def t92190 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t92190_ok : checkTreeNode 11 72 10 [1,0,4,0,0,7,6,0,3,2] [9,8] [] t92190 = true := by
  decide +kernel
def t92189 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t92189_ok : checkTreeNode 11 72 10 [1,0,4,0,7,9,6,8,3,2] [] [] t92189 = true := by
  decide +kernel
def t92188 : CertTree := (.conflictDup 2 4 7 10)
theorem t92188_ok : checkTreeNode 11 72 10 [1,0,4,9,7,0,6,8,3,2] [] [] t92188 = true := by
  decide +kernel
def t92187 : CertTree := (.conflictDup 1 3 7 10)
theorem t92187_ok : checkTreeNode 11 72 10 [1,9,4,0,7,0,6,8,3,2] [] [] t92187 = true := by
  decide +kernel
def t92186 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92186_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,6,8,3,2] [9] [] t92186 = true := by
  decide +kernel
def t92185 : CertTree := (.conflictDup 5 7 7 10)
theorem t92185_ok : checkTreeNode 11 72 10 [1,0,4,0,7,8,6,9,3,2] [] [] t92185 = true := by
  decide +kernel
def t92184 : CertTree := (.branch false t131806 [(1,t131807),(7,t131808)])
theorem t92184_ok : checkTreeNode 11 72 10 [1,0,4,9,7,8,6,0,3,2] [] [] t92184 = true := by
  dsimp only [t92184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131806_ok,t131807_ok,t131808_ok]
  decide +kernel
def t92183 : CertTree := (.conflictDup 0 3 5 7)
theorem t92183_ok : checkTreeNode 11 72 10 [1,9,4,0,7,8,6,0,3,2] [] [] t92183 = true := by
  decide +kernel
def t92182 : CertTree := (.branch false t131802 [(1,t131803),(3,t131804),(7,t131805)])
theorem t92182_ok : checkTreeNode 11 72 10 [1,0,4,0,7,8,6,0,3,2] [9] [] t92182 = true := by
  dsimp only [t92182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131802_ok,t131803_ok,t131804_ok,t131805_ok]
  decide +kernel
def t92181 : CertTree := (.conflictDup 2 4 7 9)
theorem t92181_ok : checkTreeNode 11 72 10 [1,0,4,8,7,0,6,9,3,2] [] [] t92181 = true := by
  decide +kernel
def t92180 : CertTree := (.conflictDup 3 5 5 7)
theorem t92180_ok : checkTreeNode 11 72 10 [1,0,4,8,7,9,6,0,3,2] [] [] t92180 = true := by
  decide +kernel
def t92179 : CertTree := (.advance 0 2 t131801)
theorem t92179_ok : checkTreeNode 11 72 10 [1,9,4,8,7,0,6,0,3,2] [] [] t92179 = true := by
  dsimp only [t92179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131801_ok]
  decide +kernel
def t92178 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t92178_ok : checkTreeNode 11 72 10 [1,0,4,8,7,0,6,0,3,2] [9] [] t92178 = true := by
  decide +kernel
def t92177 : CertTree := (.branch false t131797 [(3,t131798),(5,t131799),(7,t131800)])
theorem t92177_ok : checkTreeNode 11 72 10 [1,8,4,0,7,0,6,0,3,2] [] [] t92177 = true := by
  dsimp only [t92177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131797_ok,t131798_ok,t131799_ok,t131800_ok]
  decide +kernel
def t92176 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92176_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,6,9,3,2] [8] [] t92176 = true := by
  decide +kernel
def t92175 : CertTree := (.branch false t131793 [(1,t131794),(3,t131795),(7,t131796)])
theorem t92175_ok : checkTreeNode 11 72 10 [1,0,4,0,7,9,6,0,3,2] [8] [] t92175 = true := by
  dsimp only [t92175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131793_ok,t131794_ok,t131795_ok,t131796_ok]
  decide +kernel
def t92174 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t92174_ok : checkTreeNode 11 72 10 [1,0,4,9,7,0,6,0,3,2] [8] [] t92174 = true := by
  decide +kernel
def t92173 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c731458a41842082102),(3333,p 0x318c)] [])
theorem t92173_ok : checkTreeNode 11 72 10 [1,9,4,0,7,0,6,0,3,2] [8] [] t92173 = true := by
  decide +kernel
def t92172 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92172_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,6,0,3,2] [9,8] [] t92172 = true := by
  decide +kernel
def t92171 : CertTree := (.conflictDup 5 7 7 10)
theorem t92171_ok : checkTreeNode 11 72 10 [1,0,4,7,0,8,6,9,3,2] [] [] t92171 = true := by
  decide +kernel
def t92170 : CertTree := (.branch false t131790 [(1,t131791),(7,t131792)])
theorem t92170_ok : checkTreeNode 11 72 10 [1,0,4,7,9,8,6,0,3,2] [] [] t92170 = true := by
  dsimp only [t92170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131790_ok,t131791_ok,t131792_ok]
  decide +kernel
def t92169 : CertTree := (.conflictDup 0 3 5 7)
theorem t92169_ok : checkTreeNode 11 72 10 [1,9,4,7,0,8,6,0,3,2] [] [] t92169 = true := by
  decide +kernel
def t92168 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92168_ok : checkTreeNode 11 72 10 [1,0,4,7,0,8,6,0,3,2] [9] [] t92168 = true := by
  decide +kernel
def t92167 : CertTree := (.conflictDup 3 5 6 8)
theorem t92167_ok : checkTreeNode 11 72 10 [1,0,4,7,8,0,6,9,3,2] [] [] t92167 = true := by
  decide +kernel
def t92166 : CertTree := (.conflictDup 3 5 5 7)
theorem t92166_ok : checkTreeNode 11 72 10 [1,0,4,7,8,9,6,0,3,2] [] [] t92166 = true := by
  decide +kernel
def t92165 : CertTree := (.advance 0 2 t131789)
theorem t92165_ok : checkTreeNode 11 72 10 [1,9,4,7,8,0,6,0,3,2] [] [] t92165 = true := by
  dsimp only [t92165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131789_ok]
  decide +kernel
def t92164 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t92164_ok : checkTreeNode 11 72 10 [1,0,4,7,8,0,6,0,3,2] [9] [] t92164 = true := by
  decide +kernel
def t92163 : CertTree := (.branch false t131785 [(4,t131786),(5,t131787),(7,t131788)])
theorem t92163_ok : checkTreeNode 11 72 10 [1,8,4,7,0,0,6,0,3,2] [] [] t92163 = true := by
  dsimp only [t92163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131785_ok,t131786_ok,t131787_ok,t131788_ok]
  decide +kernel
def t92162 : CertTree := (.conflictDup 0 3 7 9)
theorem t92162_ok : checkTreeNode 11 72 10 [1,7,4,0,0,0,6,9,3,2] [] [] t92162 = true := by
  decide +kernel
def t92161 : CertTree := (.branch false t131781 [(3,t131782),(4,t131783),(7,t131784)])
theorem t92161_ok : checkTreeNode 11 72 10 [1,7,4,0,0,9,6,0,3,2] [] [] t92161 = true := by
  dsimp only [t92161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131781_ok,t131782_ok,t131783_ok,t131784_ok]
  decide +kernel
def t92160 : CertTree := (.branch false t131777 [(3,t131778),(5,t131779),(7,t131780)])
theorem t92160_ok : checkTreeNode 11 72 10 [1,7,4,0,9,0,6,0,3,2] [] [] t92160 = true := by
  dsimp only [t92160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131777_ok,t131778_ok,t131779_ok,t131780_ok]
  decide +kernel
def t92159 : CertTree := (.branch false t131773 [(4,t131774),(5,t131775),(7,t131776)])
theorem t92159_ok : checkTreeNode 11 72 10 [1,7,4,9,0,0,6,0,3,2] [] [] t92159 = true := by
  dsimp only [t92159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131773_ok,t131774_ok,t131775_ok,t131776_ok]
  decide +kernel
def t92158 : CertTree := (.dual 2 [(1,p 0x21081a5922106),(1,p 0x21081a294a)] [])
theorem t92158_ok : checkTreeNode 11 72 10 [1,7,4,0,0,0,6,0,3,2] [9] [] t92158 = true := by
  decide +kernel
def t55826 : CertTree := (.dual 16 [(2,p 0x2a41cc3c62905922082),(1,p 0x1e39cc34629048a1082)] [])
theorem t55826_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,0,8,3,2] [6] [] t55826 = true := by
  decide +kernel
def t55825 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t55825_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,8,0,3,2] [6] [] t55825 = true := by
  decide +kernel
def t55824 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t55824_ok : checkTreeNode 11 72 9 [1,0,0,4,8,7,0,0,3,2] [6] [] t55824 = true := by
  decide +kernel
def t55823 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55823_ok : checkTreeNode 11 72 9 [1,0,8,4,0,7,0,0,3,2] [6] [] t55823 = true := by
  decide +kernel
def t55822 : CertTree := (.advance 0 2 t92213)
theorem t55822_ok : checkTreeNode 11 72 9 [1,8,0,4,0,7,0,0,3,2] [6] [] t55822 = true := by
  dsimp only [t55822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92213_ok]
  decide +kernel
def t55821 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55821_ok : checkTreeNode 11 72 9 [1,0,0,4,0,7,0,0,3,2] [8,6] [] t55821 = true := by
  decide +kernel
def t55820 : CertTree := (.dual 8 [(1,p 0x3cb14830e1882),(1,p 0x34b10830e1882),(1,p 0x2108)] [])
theorem t55820_ok : checkTreeNode 11 72 9 [1,0,4,0,0,8,7,6,3,2] [] [] t55820 = true := by
  decide +kernel
def t55819 : CertTree := (.advance 7 9 t92212)
theorem t55819_ok : checkTreeNode 11 72 9 [1,0,4,0,8,0,7,6,3,2] [] [] t55819 = true := by
  dsimp only [t55819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92212_ok]
  decide +kernel
def t55818 : CertTree := (.dual 4 [(1,p 0x3cb14a40e1882),(2,p 0x1a294a)] [])
theorem t55818_ok : checkTreeNode 11 72 9 [1,0,4,8,0,0,7,6,3,2] [] [] t55818 = true := by
  decide +kernel
def t55817 : CertTree := (.conflictDup 0 2 7 9)
theorem t55817_ok : checkTreeNode 11 72 9 [1,8,4,0,0,0,7,6,3,2] [] [] t55817 = true := by
  decide +kernel
def t55816 : CertTree := (.dual 30 [(1,p 0x1544f1883162882),(2,p 0x113cd1483122082),(2,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t55816_ok : checkTreeNode 11 72 9 [1,0,4,0,0,0,7,6,3,2] [8] [] t55816 = true := by
  decide +kernel
def t55815 : CertTree := (.dual 8 [(1,p 0x3cb14830e1882),(1,p 0x34b10830e1882),(1,p 0x2108)] [])
theorem t55815_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,8,6,3,2] [] [] t55815 = true := by
  decide +kernel
def t55814 : CertTree := (.advance 7 9 t92211)
theorem t55814_ok : checkTreeNode 11 72 9 [1,0,4,0,8,7,0,6,3,2] [] [] t55814 = true := by
  dsimp only [t55814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92211_ok]
  decide +kernel
def t55813 : CertTree := (.advance 7 9 t92210)
theorem t55813_ok : checkTreeNode 11 72 9 [1,0,4,8,0,7,0,6,3,2] [] [] t55813 = true := by
  dsimp only [t55813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92210_ok]
  decide +kernel
def t55812 : CertTree := (.conflictDup 0 2 7 9)
theorem t55812_ok : checkTreeNode 11 72 9 [1,8,4,0,0,7,0,6,3,2] [] [] t55812 = true := by
  decide +kernel
def t55811 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t55811_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,0,6,3,2] [8] [] t55811 = true := by
  decide +kernel
def t55810 : CertTree := (.advance 7 9 t92209)
theorem t55810_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,8,6,3,2] [] [] t55810 = true := by
  dsimp only [t55810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92209_ok]
  decide +kernel
def t55809 : CertTree := (.advance 7 9 t92208)
theorem t55809_ok : checkTreeNode 11 72 9 [1,0,4,0,7,8,0,6,3,2] [] [] t55809 = true := by
  dsimp only [t55809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92208_ok]
  decide +kernel
def t55808 : CertTree := (.advance 7 9 t92207)
theorem t55808_ok : checkTreeNode 11 72 9 [1,0,4,8,7,0,0,6,3,2] [] [] t55808 = true := by
  dsimp only [t55808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92207_ok]
  decide +kernel
def t55807 : CertTree := (.conflictDup 0 2 7 9)
theorem t55807_ok : checkTreeNode 11 72 9 [1,8,4,0,7,0,0,6,3,2] [] [] t55807 = true := by
  decide +kernel
def t55806 : CertTree := (.dual 20 [(2,p 0x2a78e628d14830e1882),(2,p 0x2278c628b14830e1882),(1,p 0x79e318a14840e1882)] [])
theorem t55806_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,0,6,3,2] [8] [] t55806 = true := by
  decide +kernel
def t55805 : CertTree := (.dual 10 [(1,p 0x3cd1483122082),(1,p 0x3cb10830e1882)] [])
theorem t55805_ok : checkTreeNode 11 72 9 [1,0,4,0,0,8,6,7,3,2] [] [] t55805 = true := by
  decide +kernel
def t55804 : CertTree := (.branch false t92203 [(1,t92204),(3,t92205),(5,t92206)])
theorem t55804_ok : checkTreeNode 11 72 9 [1,0,4,0,8,0,6,7,3,2] [] [] t55804 = true := by
  dsimp only [t55804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92203_ok,t92204_ok,t92205_ok,t92206_ok]
  decide +kernel
def t55803 : CertTree := (.conflictDup 2 4 7 10)
theorem t55803_ok : checkTreeNode 11 72 9 [1,0,4,8,0,0,6,7,3,2] [] [] t55803 = true := by
  decide +kernel
def t55802 : CertTree := (.conflictDup 1 3 7 10)
theorem t55802_ok : checkTreeNode 11 72 9 [1,8,4,0,0,0,6,7,3,2] [] [] t55802 = true := by
  decide +kernel
def t55801 : CertTree := (.dual 30 [(1,p 0x1544f1883162882),(2,p 0x113cd1483122082),(2,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t55801_ok : checkTreeNode 11 72 9 [1,0,4,0,0,0,6,7,3,2] [8] [] t55801 = true := by
  decide +kernel
def t55800 : CertTree := (.conflictDup 5 7 7 10)
theorem t55800_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,6,8,3,2] [] [] t55800 = true := by
  decide +kernel
def t55799 : CertTree := (.branch false t92199 [(1,t92200),(3,t92201),(7,t92202)])
theorem t55799_ok : checkTreeNode 11 72 9 [1,0,4,0,8,7,6,0,3,2] [] [] t55799 = true := by
  dsimp only [t55799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92199_ok,t92200_ok,t92201_ok,t92202_ok]
  decide +kernel
def t55798 : CertTree := (.branch false t92195 [(1,t92196),(4,t92197),(7,t92198)])
theorem t55798_ok : checkTreeNode 11 72 9 [1,0,4,8,0,7,6,0,3,2] [] [] t55798 = true := by
  dsimp only [t55798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92195_ok,t92196_ok,t92197_ok,t92198_ok]
  decide +kernel
def t55797 : CertTree := (.conflictDup 0 3 5 7)
theorem t55797_ok : checkTreeNode 11 72 9 [1,8,4,0,0,7,6,0,3,2] [] [] t55797 = true := by
  decide +kernel
def t55796 : CertTree := (.branch false t92190 [(1,t92191),(3,t92192),(4,t92193),(7,t92194)])
theorem t55796_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,6,0,3,2] [8] [] t55796 = true := by
  dsimp only [t55796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92190_ok,t92191_ok,t92192_ok,t92193_ok,t92194_ok]
  decide +kernel
def t55795 : CertTree := (.branch false t92186 [(1,t92187),(3,t92188),(5,t92189)])
theorem t55795_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,6,8,3,2] [] [] t55795 = true := by
  dsimp only [t55795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92186_ok,t92187_ok,t92188_ok,t92189_ok]
  decide +kernel
def t55794 : CertTree := (.branch false t92182 [(1,t92183),(3,t92184),(7,t92185)])
theorem t55794_ok : checkTreeNode 11 72 9 [1,0,4,0,7,8,6,0,3,2] [] [] t55794 = true := by
  dsimp only [t55794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92182_ok,t92183_ok,t92184_ok,t92185_ok]
  decide +kernel
def t55793 : CertTree := (.branch false t92178 [(1,t92179),(5,t92180),(7,t92181)])
theorem t55793_ok : checkTreeNode 11 72 9 [1,0,4,8,7,0,6,0,3,2] [] [] t55793 = true := by
  dsimp only [t55793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92178_ok,t92179_ok,t92180_ok,t92181_ok]
  decide +kernel
def t55792 : CertTree := (.advance 0 2 t92177)
theorem t55792_ok : checkTreeNode 11 72 9 [1,8,4,0,7,0,6,0,3,2] [] [] t55792 = true := by
  dsimp only [t55792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92177_ok]
  decide +kernel
def t55791 : CertTree := (.branch false t92172 [(1,t92173),(3,t92174),(5,t92175),(7,t92176)])
theorem t55791_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,6,0,3,2] [8] [] t55791 = true := by
  dsimp only [t55791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92172_ok,t92173_ok,t92174_ok,t92175_ok,t92176_ok]
  decide +kernel
def t55790 : CertTree := (.conflictDup 2 4 7 9)
theorem t55790_ok : checkTreeNode 11 72 9 [1,0,4,7,0,0,6,8,3,2] [] [] t55790 = true := by
  decide +kernel
def t55789 : CertTree := (.branch false t92168 [(1,t92169),(4,t92170),(7,t92171)])
theorem t55789_ok : checkTreeNode 11 72 9 [1,0,4,7,0,8,6,0,3,2] [] [] t55789 = true := by
  dsimp only [t55789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92168_ok,t92169_ok,t92170_ok,t92171_ok]
  decide +kernel
def t55788 : CertTree := (.branch false t92164 [(1,t92165),(5,t92166),(7,t92167)])
theorem t55788_ok : checkTreeNode 11 72 9 [1,0,4,7,8,0,6,0,3,2] [] [] t55788 = true := by
  dsimp only [t55788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92164_ok,t92165_ok,t92166_ok,t92167_ok]
  decide +kernel
def t55787 : CertTree := (.advance 0 2 t92163)
theorem t55787_ok : checkTreeNode 11 72 9 [1,8,4,7,0,0,6,0,3,2] [] [] t55787 = true := by
  dsimp only [t55787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92163_ok]
  decide +kernel
def t55786 : CertTree := (.dual 10003 [(53,p 0x54a41c99e39481ca31a3082),(263,p 0x54a41c89e314818a3122082),(947,p 0x54a41c89e314814a3122082),(53,p 0x54941c89e314814a3122082),(263,p 0xa42079a314814a3122082),(158,p 0xd14a50a1082),(316,p 0x318c)] [])
theorem t55786_ok : checkTreeNode 11 72 9 [1,0,4,7,0,0,6,0,3,2] [8] [] t55786 = true := by
  decide +kernel
def t55785 : CertTree := (.branch false t92158 [(3,t92159),(4,t92160),(5,t92161),(7,t92162)])
theorem t55785_ok : checkTreeNode 11 72 9 [1,7,4,0,0,0,6,0,3,2] [] [] t55785 = true := by
  dsimp only [t55785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92158_ok,t92159_ok,t92160_ok,t92161_ok,t92162_ok]
  decide +kernel
def t28831 : CertTree := (.dual 10004 [(78,p 0x5554c929069a2882),(310,p 0x5533c62905922082),(620,p 0x5533462905922082),(310,p 0x5513462905922082),(232,p 0x3cd34629048a1082),(698,p 0x34b14a40a1082)] [])
theorem t28831_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,0,7,3,2] [6] [] t28831 = true := by
  decide +kernel
def t28830 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t28830_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,7,0,3,2] [6] [] t28830 = true := by
  decide +kernel
def t28829 : CertTree := (.branch false t55821 [(1,t55822),(2,t55823),(4,t55824),(6,t55825),(7,t55826)])
theorem t28829_ok : checkTreeNode 11 72 8 [1,0,0,4,0,7,0,0,3,2] [6] [] t28829 = true := by
  dsimp only [t28829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55821_ok,t55822_ok,t55823_ok,t55824_ok,t55825_ok,t55826_ok]
  decide +kernel
def t28828 : CertTree := (.dual 10004 [(455,p 0xaaaa9062873106962882),(606,p 0xaaa78e62863105922082),(606,p 0x54f34631448a1082),(757,p 0xf18c60a1082)] [])
theorem t28828_ok : checkTreeNode 11 72 8 [1,0,0,4,7,0,0,0,3,2] [6] [] t28828 = true := by
  decide +kernel
def t28827 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t28827_ok : checkTreeNode 11 72 8 [1,0,7,4,0,0,0,0,3,2] [6] [] t28827 = true := by
  decide +kernel
def t28826 : CertTree := (.dual 1 [(1,p 0x44f34529418c6)] [])
theorem t28826_ok : checkTreeNode 11 72 8 [1,7,0,4,0,0,0,0,3,2] [6] [] t28826 = true := by
  decide +kernel
def t28825 : CertTree := (.dual 30 [(1,p 0x155554472906962882),(2,p 0x155513c62905922082),(2,p 0x153cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t28825_ok : checkTreeNode 11 72 8 [1,0,0,4,0,0,0,0,3,2] [7,6] [] t28825 = true := by
  decide +kernel
def t28824 : CertTree := (.branch false t55816 [(1,t55817),(3,t55818),(4,t55819),(5,t55820)])
theorem t28824_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,7,6,3,2] [] [] t28824 = true := by
  dsimp only [t28824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55816_ok,t55817_ok,t55818_ok,t55819_ok,t55820_ok]
  decide +kernel
def t28823 : CertTree := (.branch false t55811 [(1,t55812),(3,t55813),(4,t55814),(6,t55815)])
theorem t28823_ok : checkTreeNode 11 72 8 [1,0,4,0,0,7,0,6,3,2] [] [] t28823 = true := by
  dsimp only [t28823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55811_ok,t55812_ok,t55813_ok,t55814_ok,t55815_ok]
  decide +kernel
def t28822 : CertTree := (.branch false t55806 [(1,t55807),(3,t55808),(5,t55809),(6,t55810)])
theorem t28822_ok : checkTreeNode 11 72 8 [1,0,4,0,7,0,0,6,3,2] [] [] t28822 = true := by
  dsimp only [t28822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55806_ok,t55807_ok,t55808_ok,t55809_ok,t55810_ok]
  decide +kernel
def t28821 : CertTree := (.conflictDup 2 4 7 10)
theorem t28821_ok : checkTreeNode 11 72 8 [1,0,4,7,0,0,0,6,3,2] [] [] t28821 = true := by
  decide +kernel
def t28820 : CertTree := (.conflictDup 1 3 7 10)
theorem t28820_ok : checkTreeNode 11 72 8 [1,7,4,0,0,0,0,6,3,2] [] [] t28820 = true := by
  decide +kernel
def t28819 : CertTree := (.dual 10002 [(417,p 0x55334d1883122082),(625,p 0x55134b14830e1882),(833,p 0x4cd34b14830e1882),(417,p 0x44d34910830e1882),(833,p 0x1a294a),(1250,p 0x318c)] [])
theorem t28819_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,0,6,3,2] [7] [] t28819 = true := by
  decide +kernel
def t28818 : CertTree := (.branch false t55801 [(1,t55802),(3,t55803),(4,t55804),(5,t55805)])
theorem t28818_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,6,7,3,2] [] [] t28818 = true := by
  dsimp only [t28818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55801_ok,t55802_ok,t55803_ok,t55804_ok,t55805_ok]
  decide +kernel
def t28817 : CertTree := (.branch false t55796 [(1,t55797),(3,t55798),(4,t55799),(7,t55800)])
theorem t28817_ok : checkTreeNode 11 72 8 [1,0,4,0,0,7,6,0,3,2] [] [] t28817 = true := by
  dsimp only [t28817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55796_ok,t55797_ok,t55798_ok,t55799_ok,t55800_ok]
  decide +kernel
def t28816 : CertTree := (.branch false t55791 [(1,t55792),(3,t55793),(5,t55794),(7,t55795)])
theorem t28816_ok : checkTreeNode 11 72 8 [1,0,4,0,7,0,6,0,3,2] [] [] t28816 = true := by
  dsimp only [t28816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55791_ok,t55792_ok,t55793_ok,t55794_ok,t55795_ok]
  decide +kernel
def t28815 : CertTree := (.branch false t55786 [(1,t55787),(4,t55788),(5,t55789),(7,t55790)])
theorem t28815_ok : checkTreeNode 11 72 8 [1,0,4,7,0,0,6,0,3,2] [] [] t28815 = true := by
  dsimp only [t28815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55786_ok,t55787_ok,t55788_ok,t55789_ok,t55790_ok]
  decide +kernel
def t28814 : CertTree := (.advance 0 2 t55785)
theorem t28814_ok : checkTreeNode 11 72 8 [1,7,4,0,0,0,6,0,3,2] [] [] t28814 = true := by
  dsimp only [t28814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55785_ok]
  decide +kernel
def t28813 : CertTree := (.dual 10000 [(833,p 0xa9483913cd1483122082),(278,p 0xa94838f3cd1483122082),(556,p 0xa90838f3cb10830e1882),(277,p 0x10840f34910830e1882),(556,p 0x1a294a)] [])
theorem t28813_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,6,0,3,2] [7] [] t28813 = true := by
  decide +kernel
def t12053 : CertTree := (.branch false t28825 [(1,t28826),(2,t28827),(4,t28828),(5,t28829),(6,t28830),(7,t28831)])
theorem t12053_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,0,3,2] [6] [] t12053 = true := by
  dsimp only [t12053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28825_ok,t28826_ok,t28827_ok,t28828_ok,t28829_ok,t28830_ok,t28831_ok]
  decide +kernel
def t12052 : CertTree := (.branch false t28819 [(1,t28820),(3,t28821),(4,t28822),(5,t28823),(6,t28824)])
theorem t12052_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,6,3,2] [] [] t12052 = true := by
  dsimp only [t12052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28819_ok,t28820_ok,t28821_ok,t28822_ok,t28823_ok,t28824_ok]
  decide +kernel
def t12051 : CertTree := (.branch false t28813 [(1,t28814),(3,t28815),(4,t28816),(5,t28817),(7,t28818)])
theorem t12051_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,6,0,3,2] [] [] t12051 = true := by
  dsimp only [t12051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28813_ok,t28814_ok,t28815_ok,t28816_ok,t28817_ok,t28818_ok]
  decide +kernel
end Pure11L72
