import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229075 : CertTree := (.conflictDup 4 7 7 10)
theorem t229075_ok : checkTreeNode 11 72 17 [1,3,10,11,8,9,6,16,5,2] [12] [] t229075 = true := by
  decide +kernel
def t229074 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229074_ok : checkTreeNode 11 72 17 [1,3,10,11,8,9,6,0,5,2] [16,12] [] t229074 = true := by
  decide +kernel
def t229073 : CertTree := (.conflictDup 1 4 7 9)
theorem t229073_ok : checkTreeNode 11 72 17 [1,3,10,8,11,9,6,16,5,2] [12] [] t229073 = true := by
  decide +kernel
def t229072 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229072_ok : checkTreeNode 11 72 17 [1,3,10,8,11,9,6,0,5,2] [16,12] [] t229072 = true := by
  decide +kernel
def t226863 : CertTree := (.branch false t229074 [(7,t229075)])
theorem t226863_ok : checkTreeNode 11 72 16 [1,3,10,11,8,9,6,0,5,2] [12] [] t226863 = true := by
  dsimp only [t226863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229074_ok,t229075_ok]
  decide +kernel
def t226862 : CertTree := (.conflictDup 1 4 7 10)
theorem t226862_ok : checkTreeNode 11 72 16 [1,3,10,9,8,12,6,15,5,2] [11] [] t226862 = true := by
  decide +kernel
def t226861 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226861_ok : checkTreeNode 11 72 16 [1,3,10,9,8,12,6,0,5,2] [15,11] [] t226861 = true := by
  decide +kernel
def t226860 : CertTree := (.branch false t229072 [(7,t229073)])
theorem t226860_ok : checkTreeNode 11 72 16 [1,3,10,8,11,9,6,0,5,2] [12] [] t226860 = true := by
  dsimp only [t226860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229072_ok,t229073_ok]
  decide +kernel
def t222636 : CertTree := (.advance 5 7 t226863)
theorem t222636_ok : checkTreeNode 11 72 15 [1,3,10,11,8,9,6,0,5,2] [12] [] t222636 = true := by
  dsimp only [t222636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226863_ok]
  decide +kernel
def t222635 : CertTree := (.branch false t226861 [(7,t226862)])
theorem t222635_ok : checkTreeNode 11 72 15 [1,3,10,9,8,12,6,0,5,2] [11] [] t222635 = true := by
  dsimp only [t222635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226861_ok,t226862_ok]
  decide +kernel
def t222634 : CertTree := (.advance 5 7 t226860)
theorem t222634_ok : checkTreeNode 11 72 15 [1,3,10,8,11,9,6,0,5,2] [12] [] t222634 = true := by
  dsimp only [t222634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226860_ok]
  decide +kernel
def t222633 : CertTree := (.conflictDup 3 5 6 10)
theorem t222633_ok : checkTreeNode 11 72 15 [1,3,8,14,9,13,6,10,5,2] [] [] t222633 = true := by
  decide +kernel
def t222632 : CertTree := (.dual 1 [] [])
theorem t222632_ok : checkTreeNode 11 72 15 [1,3,8,0,9,13,6,10,5,2] [14] [] t222632 = true := by
  decide +kernel
def t222631 : CertTree := (.conflictDup 0 4 7 10)
theorem t222631_ok : checkTreeNode 11 72 15 [1,3,8,9,13,10,6,14,5,2] [] [] t222631 = true := by
  decide +kernel
def t222630 : CertTree := (.dual 1 [] [])
theorem t222630_ok : checkTreeNode 11 72 15 [1,3,8,9,13,10,6,0,5,2] [14] [] t222630 = true := by
  decide +kernel
def t212813 : CertTree := (.conflictDup 0 4 6 10)
theorem t212813_ok : checkTreeNode 11 72 14 [1,3,12,10,9,8,6,13,5,2] [11] [] t212813 = true := by
  decide +kernel
def t212812 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212812_ok : checkTreeNode 11 72 14 [1,3,12,10,9,8,6,0,5,2] [13,11] [] t212812 = true := by
  decide +kernel
def t212811 : CertTree := (.conflictDup 0 3 7 10)
theorem t212811_ok : checkTreeNode 11 72 14 [1,3,13,9,11,8,6,10,5,2] [12] [] t212811 = true := by
  decide +kernel
def t212810 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212810_ok : checkTreeNode 11 72 14 [1,3,0,9,11,8,6,10,5,2] [13,12] [] t212810 = true := by
  decide +kernel
def t212809 : CertTree := (.conflictDup 1 3 7 9)
theorem t212809_ok : checkTreeNode 11 72 14 [1,3,13,9,12,8,6,11,5,2] [10] [] t212809 = true := by
  decide +kernel
def t212808 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212808_ok : checkTreeNode 11 72 14 [1,3,0,9,12,8,6,11,5,2] [13,10] [] t212808 = true := by
  decide +kernel
def t212807 : CertTree := (.conflictDup 4 6 7 9)
theorem t212807_ok : checkTreeNode 11 72 14 [1,3,12,11,10,8,6,13,5,2] [9] [] t212807 = true := by
  decide +kernel
def t212806 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212806_ok : checkTreeNode 11 72 14 [1,3,12,11,10,8,6,0,5,2] [13,9] [] t212806 = true := by
  decide +kernel
def t212805 : CertTree := (.advance 0 3 t222636)
theorem t212805_ok : checkTreeNode 11 72 14 [1,3,10,11,8,9,6,0,5,2] [12] [] t212805 = true := by
  dsimp only [t212805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222636_ok]
  decide +kernel
def t212804 : CertTree := (.advance 0 3 t222635)
theorem t212804_ok : checkTreeNode 11 72 14 [1,3,10,9,8,12,6,0,5,2] [11] [] t212804 = true := by
  dsimp only [t212804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222635_ok]
  decide +kernel
def t212803 : CertTree := (.conflictDup 3 5 7 10)
theorem t212803_ok : checkTreeNode 11 72 14 [1,3,11,12,8,10,6,13,5,2] [9] [] t212803 = true := by
  decide +kernel
def t212802 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212802_ok : checkTreeNode 11 72 14 [1,3,11,12,8,10,6,0,5,2] [13,9] [] t212802 = true := by
  decide +kernel
def t212801 : CertTree := (.conflictDup 1 3 7 10)
theorem t212801_ok : checkTreeNode 11 72 14 [1,3,13,8,10,11,6,9,5,2] [12] [] t212801 = true := by
  decide +kernel
def t212800 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212800_ok : checkTreeNode 11 72 14 [1,3,0,8,10,11,6,9,5,2] [13,12] [] t212800 = true := by
  decide +kernel
def t212799 : CertTree := (.advance 0 3 t222634)
theorem t212799_ok : checkTreeNode 11 72 14 [1,3,10,8,11,9,6,0,5,2] [12] [] t212799 = true := by
  dsimp only [t212799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222634_ok]
  decide +kernel
def t212798 : CertTree := (.conflictDup 1 3 7 9)
theorem t212798_ok : checkTreeNode 11 72 14 [1,3,13,8,12,9,6,11,5,2] [10] [] t212798 = true := by
  decide +kernel
def t212797 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212797_ok : checkTreeNode 11 72 14 [1,3,0,8,12,9,6,11,5,2] [13,10] [] t212797 = true := by
  decide +kernel
def t212796 : CertTree := (.conflictDup 5 7 7 9)
theorem t212796_ok : checkTreeNode 11 72 14 [1,3,11,8,9,12,6,13,5,2] [10] [] t212796 = true := by
  decide +kernel
def t212795 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212795_ok : checkTreeNode 11 72 14 [1,3,11,8,9,12,6,0,5,2] [13,10] [] t212795 = true := by
  decide +kernel
def t212794 : CertTree := (.conflictDup 2 4 7 10)
theorem t212794_ok : checkTreeNode 11 72 14 [1,3,12,8,10,11,6,13,5,2] [9] [] t212794 = true := by
  decide +kernel
def t212793 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212793_ok : checkTreeNode 11 72 14 [1,3,12,8,10,11,6,0,5,2] [13,9] [] t212793 = true := by
  decide +kernel
def t212792 : CertTree := (.conflictDup 4 6 6 8)
theorem t212792_ok : checkTreeNode 11 72 14 [1,3,8,0,10,9,6,13,5,2] [] [] t212792 = true := by
  decide +kernel
def t212791 : CertTree := (.conflictDup 0 4 4 7)
theorem t212791_ok : checkTreeNode 11 72 14 [1,3,8,13,10,9,6,0,5,2] [] [] t212791 = true := by
  decide +kernel
def t212790 : CertTree := (.dual 1 [] [])
theorem t212790_ok : checkTreeNode 11 72 14 [1,3,8,0,10,9,6,0,5,2] [13] [] t212790 = true := by
  decide +kernel
def t212789 : CertTree := (.conflictDup 2 4 7 9)
theorem t212789_ok : checkTreeNode 11 72 14 [1,3,8,10,0,9,6,13,5,2] [] [] t212789 = true := by
  decide +kernel
def t212788 : CertTree := (.conflictDup 0 4 4 6)
theorem t212788_ok : checkTreeNode 11 72 14 [1,3,8,10,13,9,6,0,5,2] [] [] t212788 = true := by
  decide +kernel
def t212787 : CertTree := (.dual 1 [] [])
theorem t212787_ok : checkTreeNode 11 72 14 [1,3,8,10,0,9,6,0,5,2] [13] [] t212787 = true := by
  decide +kernel
def t212786 : CertTree := (.branch false t222632 [(3,t222633)])
theorem t212786_ok : checkTreeNode 11 72 14 [1,3,8,0,9,13,6,10,5,2] [] [] t212786 = true := by
  dsimp only [t212786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222632_ok,t222633_ok]
  decide +kernel
def t212785 : CertTree := (.conflictDup 2 4 6 9)
theorem t212785_ok : checkTreeNode 11 72 14 [1,3,8,13,9,0,6,10,5,2] [] [] t212785 = true := by
  decide +kernel
def t212784 : CertTree := (.dual 1 [] [])
theorem t212784_ok : checkTreeNode 11 72 14 [1,3,8,0,9,0,6,10,5,2] [13] [] t212784 = true := by
  decide +kernel
def t212783 : CertTree := (.conflictDup 4 6 6 8)
theorem t212783_ok : checkTreeNode 11 72 14 [1,3,8,0,9,10,6,13,5,2] [] [] t212783 = true := by
  decide +kernel
def t212782 : CertTree := (.conflictDup 0 4 4 7)
theorem t212782_ok : checkTreeNode 11 72 14 [1,3,8,13,9,10,6,0,5,2] [] [] t212782 = true := by
  decide +kernel
def t212781 : CertTree := (.dual 1 [] [])
theorem t212781_ok : checkTreeNode 11 72 14 [1,3,8,0,9,10,6,0,5,2] [13] [] t212781 = true := by
  decide +kernel
def t212780 : CertTree := (.conflictDup 2 4 7 9)
theorem t212780_ok : checkTreeNode 11 72 14 [1,3,8,10,9,0,6,13,5,2] [] [] t212780 = true := by
  decide +kernel
def t212779 : CertTree := (.conflictDup 3 5 5 7)
theorem t212779_ok : checkTreeNode 11 72 14 [1,3,8,10,9,13,6,0,5,2] [] [] t212779 = true := by
  decide +kernel
def t212778 : CertTree := (.dual 1 [] [])
theorem t212778_ok : checkTreeNode 11 72 14 [1,3,8,10,9,0,6,0,5,2] [13] [] t212778 = true := by
  decide +kernel
def t212777 : CertTree := (.conflictDup 1 4 7 10)
theorem t212777_ok : checkTreeNode 11 72 14 [1,3,8,9,0,10,6,13,5,2] [] [] t212777 = true := by
  decide +kernel
def t212776 : CertTree := (.branch false t222630 [(7,t222631)])
theorem t212776_ok : checkTreeNode 11 72 14 [1,3,8,9,13,10,6,0,5,2] [] [] t212776 = true := by
  dsimp only [t212776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222630_ok,t222631_ok]
  decide +kernel
def t212775 : CertTree := (.dual 1 [] [])
theorem t212775_ok : checkTreeNode 11 72 14 [1,3,8,9,0,10,6,0,5,2] [13] [] t212775 = true := by
  decide +kernel
def t212774 : CertTree := (.conflictDup 1 4 7 10)
theorem t212774_ok : checkTreeNode 11 72 14 [1,3,8,9,10,0,6,13,5,2] [] [] t212774 = true := by
  decide +kernel
def t212773 : CertTree := (.conflictDup 3 5 5 7)
theorem t212773_ok : checkTreeNode 11 72 14 [1,3,8,9,10,13,6,0,5,2] [] [] t212773 = true := by
  decide +kernel
def t212772 : CertTree := (.dual 1 [] [])
theorem t212772_ok : checkTreeNode 11 72 14 [1,3,8,9,10,0,6,0,5,2] [13] [] t212772 = true := by
  decide +kernel
def t193493 : CertTree := (.conflictDup 3 5 7 10)
theorem t193493_ok : checkTreeNode 11 72 13 [1,3,0,10,9,8,6,12,5,2] [11] [] t193493 = true := by
  decide +kernel
def t193492 : CertTree := (.branch false t212812 [(7,t212813)])
theorem t193492_ok : checkTreeNode 11 72 13 [1,3,12,10,9,8,6,0,5,2] [11] [] t193492 = true := by
  dsimp only [t193492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212812_ok,t212813_ok]
  decide +kernel
def t193491 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193491_ok : checkTreeNode 11 72 13 [1,3,0,10,9,8,6,0,5,2] [12,11] [] t193491 = true := by
  decide +kernel
def t193490 : CertTree := (.conflictDup 4 6 7 9)
theorem t193490_ok : checkTreeNode 11 72 13 [1,3,0,11,9,8,6,12,5,2] [10] [] t193490 = true := by
  decide +kernel
def t193489 : CertTree := (.conflictDup 2 4 4 7)
theorem t193489_ok : checkTreeNode 11 72 13 [1,3,12,11,9,8,6,0,5,2] [10] [] t193489 = true := by
  decide +kernel
def t193488 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193488_ok : checkTreeNode 11 72 13 [1,3,0,11,9,8,6,0,5,2] [12,10] [] t193488 = true := by
  decide +kernel
def t193487 : CertTree := (.conflictDup 1 3 7 9)
theorem t193487_ok : checkTreeNode 11 72 13 [1,3,12,9,11,8,6,10,5,2] [] [] t193487 = true := by
  decide +kernel
def t193486 : CertTree := (.branch false t212810 [(2,t212811)])
theorem t193486_ok : checkTreeNode 11 72 13 [1,3,0,9,11,8,6,10,5,2] [12] [] t193486 = true := by
  dsimp only [t193486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212810_ok,t212811_ok]
  decide +kernel
def t193485 : CertTree := (.conflictDup 3 5 7 10)
theorem t193485_ok : checkTreeNode 11 72 13 [1,3,0,9,10,8,6,12,5,2] [11] [] t193485 = true := by
  decide +kernel
def t193484 : CertTree := (.conflictDup 1 4 4 7)
theorem t193484_ok : checkTreeNode 11 72 13 [1,3,12,9,10,8,6,0,5,2] [11] [] t193484 = true := by
  decide +kernel
def t193483 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193483_ok : checkTreeNode 11 72 13 [1,3,0,9,10,8,6,0,5,2] [12,11] [] t193483 = true := by
  decide +kernel
def t193482 : CertTree := (.branch false t212808 [(2,t212809)])
theorem t193482_ok : checkTreeNode 11 72 13 [1,3,0,9,12,8,6,11,5,2] [10] [] t193482 = true := by
  dsimp only [t193482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212808_ok,t212809_ok]
  decide +kernel
def t193481 : CertTree := (.conflictDup 0 3 7 9)
theorem t193481_ok : checkTreeNode 11 72 13 [1,3,12,9,0,8,6,11,5,2] [10] [] t193481 = true := by
  decide +kernel
def t193480 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193480_ok : checkTreeNode 11 72 13 [1,3,0,9,0,8,6,11,5,2] [12,10] [] t193480 = true := by
  decide +kernel
def t193479 : CertTree := (.conflictDup 4 6 7 10)
theorem t193479_ok : checkTreeNode 11 72 13 [1,3,0,9,11,8,6,12,5,2] [10] [] t193479 = true := by
  decide +kernel
def t193478 : CertTree := (.conflictDup 0 4 4 7)
theorem t193478_ok : checkTreeNode 11 72 13 [1,3,12,9,11,8,6,0,5,2] [10] [] t193478 = true := by
  decide +kernel
def t193477 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193477_ok : checkTreeNode 11 72 13 [1,3,0,9,11,8,6,0,5,2] [12,10] [] t193477 = true := by
  decide +kernel
def t193476 : CertTree := (.conflictDup 4 6 6 8)
theorem t193476_ok : checkTreeNode 11 72 13 [1,3,0,11,10,8,6,12,5,2] [9] [] t193476 = true := by
  decide +kernel
def t193475 : CertTree := (.branch false t212806 [(7,t212807)])
theorem t193475_ok : checkTreeNode 11 72 13 [1,3,12,11,10,8,6,0,5,2] [9] [] t193475 = true := by
  dsimp only [t193475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212806_ok,t212807_ok]
  decide +kernel
def t193474 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193474_ok : checkTreeNode 11 72 13 [1,3,0,11,10,8,6,0,5,2] [12,9] [] t193474 = true := by
  decide +kernel
def t193473 : CertTree := (.conflictDup 4 6 7 10)
theorem t193473_ok : checkTreeNode 11 72 13 [1,3,0,10,11,8,6,12,5,2] [9] [] t193473 = true := by
  decide +kernel
def t193472 : CertTree := (.conflictDup 1 4 4 7)
theorem t193472_ok : checkTreeNode 11 72 13 [1,3,12,10,11,8,6,0,5,2] [9] [] t193472 = true := by
  decide +kernel
def t193471 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193471_ok : checkTreeNode 11 72 13 [1,3,0,10,11,8,6,0,5,2] [12,9] [] t193471 = true := by
  decide +kernel
def t193470 : CertTree := (.conflictDup 0 3 7 10)
theorem t193470_ok : checkTreeNode 11 72 13 [1,3,12,10,8,11,6,9,5,2] [] [] t193470 = true := by
  decide +kernel
def t193469 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t193469_ok : checkTreeNode 11 72 13 [1,3,0,10,8,11,6,9,5,2] [12] [] t193469 = true := by
  decide +kernel
def t193468 : CertTree := (.conflictDup 4 6 7 9)
theorem t193468_ok : checkTreeNode 11 72 13 [1,3,0,10,8,9,6,12,5,2] [11] [] t193468 = true := by
  decide +kernel
def t193467 : CertTree := (.conflictDup 1 3 5 7)
theorem t193467_ok : checkTreeNode 11 72 13 [1,3,12,10,8,9,6,0,5,2] [11] [] t193467 = true := by
  decide +kernel
def t193466 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193466_ok : checkTreeNode 11 72 13 [1,3,0,10,8,9,6,0,5,2] [12,11] [] t193466 = true := by
  decide +kernel
def t193465 : CertTree := (.conflictDup 3 5 7 10)
theorem t193465_ok : checkTreeNode 11 72 13 [1,3,10,11,8,9,6,12,5,2] [] [] t193465 = true := by
  decide +kernel
def t193464 : CertTree := (.advance 1 3 t212805)
theorem t193464_ok : checkTreeNode 11 72 13 [1,3,10,11,8,9,6,0,5,2] [12] [] t193464 = true := by
  dsimp only [t193464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212805_ok]
  decide +kernel
def t193463 : CertTree := (.conflictDup 3 5 7 10)
theorem t193463_ok : checkTreeNode 11 72 13 [1,3,0,11,8,9,6,12,5,2] [10] [] t193463 = true := by
  decide +kernel
def t193462 : CertTree := (.conflictDup 1 3 5 7)
theorem t193462_ok : checkTreeNode 11 72 13 [1,3,12,11,8,9,6,0,5,2] [10] [] t193462 = true := by
  decide +kernel
def t193461 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193461_ok : checkTreeNode 11 72 13 [1,3,0,11,8,9,6,0,5,2] [12,10] [] t193461 = true := by
  decide +kernel
def t193460 : CertTree := (.conflictDup 3 5 7 9)
theorem t193460_ok : checkTreeNode 11 72 13 [1,3,0,9,8,10,6,12,5,2] [11] [] t193460 = true := by
  decide +kernel
def t193459 : CertTree := (.conflictDup 0 3 5 7)
theorem t193459_ok : checkTreeNode 11 72 13 [1,3,12,9,8,10,6,0,5,2] [11] [] t193459 = true := by
  decide +kernel
def t193458 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193458_ok : checkTreeNode 11 72 13 [1,3,0,9,8,10,6,0,5,2] [12,11] [] t193458 = true := by
  decide +kernel
def t193457 : CertTree := (.conflictDup 2 4 7 10)
theorem t193457_ok : checkTreeNode 11 72 13 [1,3,10,9,8,0,6,12,5,2] [11] [] t193457 = true := by
  decide +kernel
def t193456 : CertTree := (.advance 1 3 t212804)
theorem t193456_ok : checkTreeNode 11 72 13 [1,3,10,9,8,12,6,0,5,2] [11] [] t193456 = true := by
  dsimp only [t193456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212804_ok]
  decide +kernel
def t193455 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193455_ok : checkTreeNode 11 72 13 [1,3,10,9,8,0,6,0,5,2] [12,11] [] t193455 = true := by
  decide +kernel
def t193454 : CertTree := (.conflictDup 3 5 7 9)
theorem t193454_ok : checkTreeNode 11 72 13 [1,3,11,9,8,0,6,12,5,2] [10] [] t193454 = true := by
  decide +kernel
def t193453 : CertTree := (.conflictDup 2 4 4 6)
theorem t193453_ok : checkTreeNode 11 72 13 [1,3,11,9,8,12,6,0,5,2] [10] [] t193453 = true := by
  decide +kernel
def t193452 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193452_ok : checkTreeNode 11 72 13 [1,3,11,9,8,0,6,0,5,2] [12,10] [] t193452 = true := by
  decide +kernel
def t193451 : CertTree := (.conflictDup 3 5 7 10)
theorem t193451_ok : checkTreeNode 11 72 13 [1,3,0,11,8,10,6,12,5,2] [9] [] t193451 = true := by
  decide +kernel
def t193450 : CertTree := (.conflictDup 0 3 5 7)
theorem t193450_ok : checkTreeNode 11 72 13 [1,3,12,11,8,10,6,0,5,2] [9] [] t193450 = true := by
  decide +kernel
def t193449 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193449_ok : checkTreeNode 11 72 13 [1,3,0,11,8,10,6,0,5,2] [12,9] [] t193449 = true := by
  decide +kernel
def t193448 : CertTree := (.conflictDup 4 6 6 8)
theorem t193448_ok : checkTreeNode 11 72 13 [1,3,11,0,8,10,6,12,5,2] [9] [] t193448 = true := by
  decide +kernel
def t193447 : CertTree := (.branch false t212802 [(7,t212803)])
theorem t193447_ok : checkTreeNode 11 72 13 [1,3,11,12,8,10,6,0,5,2] [9] [] t193447 = true := by
  dsimp only [t193447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212802_ok,t212803_ok]
  decide +kernel
def t193446 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t193446_ok : checkTreeNode 11 72 13 [1,3,11,0,8,10,6,0,5,2] [12,9] [] t193446 = true := by
  decide +kernel
def t193445 : CertTree := (.conflictDup 4 6 7 10)
theorem t193445_ok : checkTreeNode 11 72 13 [1,3,0,10,8,11,6,12,5,2] [9] [] t193445 = true := by
  decide +kernel
def t193444 : CertTree := (.conflictDup 1 4 4 7)
theorem t193444_ok : checkTreeNode 11 72 13 [1,3,12,10,8,11,6,0,5,2] [9] [] t193444 = true := by
  decide +kernel
def t193443 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193443_ok : checkTreeNode 11 72 13 [1,3,0,10,8,11,6,0,5,2] [12,9] [] t193443 = true := by
  decide +kernel
def t193442 : CertTree := (.conflictDup 0 4 6 10)
theorem t193442_ok : checkTreeNode 11 72 13 [1,3,11,10,8,0,6,12,5,2] [9] [] t193442 = true := by
  decide +kernel
def t193441 : CertTree := (.conflictDup 3 5 5 7)
theorem t193441_ok : checkTreeNode 11 72 13 [1,3,11,10,8,12,6,0,5,2] [9] [] t193441 = true := by
  decide +kernel
def t193440 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193440_ok : checkTreeNode 11 72 13 [1,3,11,10,8,0,6,0,5,2] [12,9] [] t193440 = true := by
  decide +kernel
def t193439 : CertTree := (.conflictDup 0 3 7 10)
theorem t193439_ok : checkTreeNode 11 72 13 [1,3,12,8,10,11,6,9,5,2] [] [] t193439 = true := by
  decide +kernel
def t193438 : CertTree := (.branch false t212800 [(2,t212801)])
theorem t193438_ok : checkTreeNode 11 72 13 [1,3,0,8,10,11,6,9,5,2] [12] [] t193438 = true := by
  dsimp only [t193438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212800_ok,t212801_ok]
  decide +kernel
def t193437 : CertTree := (.conflictDup 4 6 7 10)
theorem t193437_ok : checkTreeNode 11 72 13 [1,3,0,8,10,9,6,12,5,2] [11] [] t193437 = true := by
  decide +kernel
def t193436 : CertTree := (.conflictDup 1 3 5 7)
theorem t193436_ok : checkTreeNode 11 72 13 [1,3,12,8,10,9,6,0,5,2] [11] [] t193436 = true := by
  decide +kernel
def t193435 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193435_ok : checkTreeNode 11 72 13 [1,3,0,8,10,9,6,0,5,2] [12,11] [] t193435 = true := by
  decide +kernel
def t193434 : CertTree := (.conflictDup 3 5 7 10)
theorem t193434_ok : checkTreeNode 11 72 13 [1,3,10,8,11,9,6,12,5,2] [] [] t193434 = true := by
  decide +kernel
def t193433 : CertTree := (.advance 1 3 t212799)
theorem t193433_ok : checkTreeNode 11 72 13 [1,3,10,8,11,9,6,0,5,2] [12] [] t193433 = true := by
  dsimp only [t193433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212799_ok]
  decide +kernel
def t193432 : CertTree := (.branch false t212797 [(2,t212798)])
theorem t193432_ok : checkTreeNode 11 72 13 [1,3,0,8,12,9,6,11,5,2] [10] [] t193432 = true := by
  dsimp only [t193432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212797_ok,t212798_ok]
  decide +kernel
def t193431 : CertTree := (.conflictDup 0 3 7 9)
theorem t193431_ok : checkTreeNode 11 72 13 [1,3,12,8,0,9,6,11,5,2] [10] [] t193431 = true := by
  decide +kernel
def t193430 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193430_ok : checkTreeNode 11 72 13 [1,3,0,8,0,9,6,11,5,2] [12,10] [] t193430 = true := by
  decide +kernel
def t193429 : CertTree := (.conflictDup 3 5 7 10)
theorem t193429_ok : checkTreeNode 11 72 13 [1,3,0,8,11,9,6,12,5,2] [10] [] t193429 = true := by
  decide +kernel
def t193428 : CertTree := (.conflictDup 1 3 5 7)
theorem t193428_ok : checkTreeNode 11 72 13 [1,3,12,8,11,9,6,0,5,2] [10] [] t193428 = true := by
  decide +kernel
def t193427 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193427_ok : checkTreeNode 11 72 13 [1,3,0,8,11,9,6,0,5,2] [12,10] [] t193427 = true := by
  decide +kernel
def t193426 : CertTree := (.conflictDup 4 6 7 10)
theorem t193426_ok : checkTreeNode 11 72 13 [1,3,0,8,9,10,6,12,5,2] [11] [] t193426 = true := by
  decide +kernel
def t193425 : CertTree := (.conflictDup 0 3 5 7)
theorem t193425_ok : checkTreeNode 11 72 13 [1,3,12,8,9,10,6,0,5,2] [11] [] t193425 = true := by
  decide +kernel
def t193424 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193424_ok : checkTreeNode 11 72 13 [1,3,0,8,9,10,6,0,5,2] [12,11] [] t193424 = true := by
  decide +kernel
def t193423 : CertTree := (.conflictDup 3 5 7 9)
theorem t193423_ok : checkTreeNode 11 72 13 [1,3,10,8,9,0,6,12,5,2] [11] [] t193423 = true := by
  decide +kernel
def t193422 : CertTree := (.conflictDup 2 4 5 7)
theorem t193422_ok : checkTreeNode 11 72 13 [1,3,10,8,9,12,6,0,5,2] [11] [] t193422 = true := by
  decide +kernel
def t193421 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193421_ok : checkTreeNode 11 72 13 [1,3,10,8,9,0,6,0,5,2] [12,11] [] t193421 = true := by
  decide +kernel
def t193420 : CertTree := (.conflictDup 2 4 7 10)
theorem t193420_ok : checkTreeNode 11 72 13 [1,3,11,8,9,0,6,12,5,2] [10] [] t193420 = true := by
  decide +kernel
def t193419 : CertTree := (.branch false t212795 [(7,t212796)])
theorem t193419_ok : checkTreeNode 11 72 13 [1,3,11,8,9,12,6,0,5,2] [10] [] t193419 = true := by
  dsimp only [t193419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212795_ok,t212796_ok]
  decide +kernel
def t193418 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t193418_ok : checkTreeNode 11 72 13 [1,3,11,8,9,0,6,0,5,2] [12,10] [] t193418 = true := by
  decide +kernel
def t193417 : CertTree := (.conflictDup 3 5 7 10)
theorem t193417_ok : checkTreeNode 11 72 13 [1,3,0,8,11,10,6,12,5,2] [9] [] t193417 = true := by
  decide +kernel
def t193416 : CertTree := (.conflictDup 0 3 5 7)
theorem t193416_ok : checkTreeNode 11 72 13 [1,3,12,8,11,10,6,0,5,2] [9] [] t193416 = true := by
  decide +kernel
def t193415 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193415_ok : checkTreeNode 11 72 13 [1,3,0,8,11,10,6,0,5,2] [12,9] [] t193415 = true := by
  decide +kernel
def t193414 : CertTree := (.conflictDup 5 7 7 9)
theorem t193414_ok : checkTreeNode 11 72 13 [1,3,0,8,10,11,6,12,5,2] [9] [] t193414 = true := by
  decide +kernel
def t193413 : CertTree := (.branch false t212793 [(7,t212794)])
theorem t193413_ok : checkTreeNode 11 72 13 [1,3,12,8,10,11,6,0,5,2] [9] [] t193413 = true := by
  dsimp only [t193413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212793_ok,t212794_ok]
  decide +kernel
def t193412 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193412_ok : checkTreeNode 11 72 13 [1,3,0,8,10,11,6,0,5,2] [12,9] [] t193412 = true := by
  decide +kernel
def t193411 : CertTree := (.branch false t212790 [(3,t212791),(7,t212792)])
theorem t193411_ok : checkTreeNode 11 72 13 [1,3,8,0,10,9,6,0,5,2] [] [] t193411 = true := by
  dsimp only [t193411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212790_ok,t212791_ok,t212792_ok]
  decide +kernel
def t193410 : CertTree := (.branch false t212787 [(4,t212788),(7,t212789)])
theorem t193410_ok : checkTreeNode 11 72 13 [1,3,8,10,0,9,6,0,5,2] [] [] t193410 = true := by
  dsimp only [t193410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212787_ok,t212788_ok,t212789_ok]
  decide +kernel
def t193409 : CertTree := (.branch false t212784 [(3,t212785),(5,t212786)])
theorem t193409_ok : checkTreeNode 11 72 13 [1,3,8,0,9,0,6,10,5,2] [] [] t193409 = true := by
  dsimp only [t193409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212784_ok,t212785_ok,t212786_ok]
  decide +kernel
def t193408 : CertTree := (.branch false t212781 [(3,t212782),(7,t212783)])
theorem t193408_ok : checkTreeNode 11 72 13 [1,3,8,0,9,10,6,0,5,2] [] [] t193408 = true := by
  dsimp only [t193408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212781_ok,t212782_ok,t212783_ok]
  decide +kernel
def t193407 : CertTree := (.branch false t212778 [(5,t212779),(7,t212780)])
theorem t193407_ok : checkTreeNode 11 72 13 [1,3,8,10,9,0,6,0,5,2] [] [] t193407 = true := by
  dsimp only [t193407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212778_ok,t212779_ok,t212780_ok]
  decide +kernel
def t193406 : CertTree := (.branch false t212775 [(4,t212776),(7,t212777)])
theorem t193406_ok : checkTreeNode 11 72 13 [1,3,8,9,0,10,6,0,5,2] [] [] t193406 = true := by
  dsimp only [t193406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212775_ok,t212776_ok,t212777_ok]
  decide +kernel
def t193405 : CertTree := (.branch false t212772 [(5,t212773),(7,t212774)])
theorem t193405_ok : checkTreeNode 11 72 13 [1,3,8,9,10,0,6,0,5,2] [] [] t193405 = true := by
  dsimp only [t193405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212772_ok,t212773_ok,t212774_ok]
  decide +kernel
def t164505 : CertTree := (.conflictDup 4 6 6 10)
theorem t164505_ok : checkTreeNode 11 72 12 [1,3,0,9,11,10,6,8,5,2] [] [] t164505 = true := by
  decide +kernel
def t164504 : CertTree := (.conflictDup 0 3 7 10)
theorem t164504_ok : checkTreeNode 11 72 12 [1,3,11,9,0,10,6,8,5,2] [] [] t164504 = true := by
  decide +kernel
def t164503 : CertTree := (.dual 3 [(1,p 0x314a1c318818c2)] [])
theorem t164503_ok : checkTreeNode 11 72 12 [1,3,0,9,0,10,6,8,5,2] [11] [] t164503 = true := by
  decide +kernel
def t164502 : CertTree := (.conflictDup 4 6 6 8)
theorem t164502_ok : checkTreeNode 11 72 12 [1,3,0,10,9,8,6,11,5,2] [] [] t164502 = true := by
  decide +kernel
def t164501 : CertTree := (.conflictDup 1 3 5 7)
theorem t164501_ok : checkTreeNode 11 72 12 [1,3,11,10,9,8,6,0,5,2] [] [] t164501 = true := by
  decide +kernel
def t164500 : CertTree := (.branch false t193491 [(2,t193492),(7,t193493)])
theorem t164500_ok : checkTreeNode 11 72 12 [1,3,0,10,9,8,6,0,5,2] [11] [] t164500 = true := by
  dsimp only [t164500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193491_ok,t193492_ok,t193493_ok]
  decide +kernel
def t164499 : CertTree := (.conflictDup 4 6 6 8)
theorem t164499_ok : checkTreeNode 11 72 12 [1,3,0,0,9,8,6,11,5,2] [10] [] t164499 = true := by
  decide +kernel
def t164498 : CertTree := (.branch false t193488 [(2,t193489),(7,t193490)])
theorem t164498_ok : checkTreeNode 11 72 12 [1,3,0,11,9,8,6,0,5,2] [10] [] t164498 = true := by
  dsimp only [t164498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193488_ok,t193489_ok,t193490_ok]
  decide +kernel
def t164497 : CertTree := (.conflictDup 1 3 5 7)
theorem t164497_ok : checkTreeNode 11 72 12 [1,3,11,0,9,8,6,0,5,2] [10] [] t164497 = true := by
  decide +kernel
def t164496 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164496_ok : checkTreeNode 11 72 12 [1,3,0,0,9,8,6,0,5,2] [11,10] [] t164496 = true := by
  decide +kernel
def t164495 : CertTree := (.branch false t193486 [(2,t193487)])
theorem t164495_ok : checkTreeNode 11 72 12 [1,3,0,9,11,8,6,10,5,2] [] [] t164495 = true := by
  dsimp only [t164495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193486_ok,t193487_ok]
  decide +kernel
def t164494 : CertTree := (.conflictDup 0 3 7 9)
theorem t164494_ok : checkTreeNode 11 72 12 [1,3,11,9,0,8,6,10,5,2] [] [] t164494 = true := by
  decide +kernel
def t164493 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t164493_ok : checkTreeNode 11 72 12 [1,3,0,9,0,8,6,10,5,2] [11] [] t164493 = true := by
  decide +kernel
def t164492 : CertTree := (.conflictDup 4 6 7 10)
theorem t164492_ok : checkTreeNode 11 72 12 [1,3,0,9,10,8,6,11,5,2] [] [] t164492 = true := by
  decide +kernel
def t164491 : CertTree := (.conflictDup 1 3 5 7)
theorem t164491_ok : checkTreeNode 11 72 12 [1,3,11,9,10,8,6,0,5,2] [] [] t164491 = true := by
  decide +kernel
def t164490 : CertTree := (.branch false t193483 [(2,t193484),(7,t193485)])
theorem t164490_ok : checkTreeNode 11 72 12 [1,3,0,9,10,8,6,0,5,2] [11] [] t164490 = true := by
  dsimp only [t164490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193483_ok,t193484_ok,t193485_ok]
  decide +kernel
def t164489 : CertTree := (.branch false t193480 [(2,t193481),(4,t193482)])
theorem t164489_ok : checkTreeNode 11 72 12 [1,3,0,9,0,8,6,11,5,2] [10] [] t164489 = true := by
  dsimp only [t164489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193480_ok,t193481_ok,t193482_ok]
  decide +kernel
def t164488 : CertTree := (.branch false t193477 [(2,t193478),(7,t193479)])
theorem t164488_ok : checkTreeNode 11 72 12 [1,3,0,9,11,8,6,0,5,2] [10] [] t164488 = true := by
  dsimp only [t164488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193477_ok,t193478_ok,t193479_ok]
  decide +kernel
def t164487 : CertTree := (.conflictDup 1 3 5 7)
theorem t164487_ok : checkTreeNode 11 72 12 [1,3,11,9,0,8,6,0,5,2] [10] [] t164487 = true := by
  decide +kernel
def t164486 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164486_ok : checkTreeNode 11 72 12 [1,3,0,9,0,8,6,0,5,2] [11,10] [] t164486 = true := by
  decide +kernel
def t164485 : CertTree := (.conflictDup 4 6 7 10)
theorem t164485_ok : checkTreeNode 11 72 12 [1,3,9,0,10,8,6,11,5,2] [] [] t164485 = true := by
  decide +kernel
def t164484 : CertTree := (.conflictDup 0 4 4 7)
theorem t164484_ok : checkTreeNode 11 72 12 [1,3,9,11,10,8,6,0,5,2] [] [] t164484 = true := by
  decide +kernel
def t164483 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t164483_ok : checkTreeNode 11 72 12 [1,3,9,0,10,8,6,0,5,2] [11] [] t164483 = true := by
  decide +kernel
def t164482 : CertTree := (.conflictDup 1 4 6 9)
theorem t164482_ok : checkTreeNode 11 72 12 [1,3,9,10,0,8,6,11,5,2] [] [] t164482 = true := by
  decide +kernel
def t164481 : CertTree := (.conflictDup 2 4 4 6)
theorem t164481_ok : checkTreeNode 11 72 12 [1,3,9,10,11,8,6,0,5,2] [] [] t164481 = true := by
  decide +kernel
def t164480 : CertTree := (.dual 8 [(1,p 0x2a520e25061e2948),(4,p 0x294a)] [])
theorem t164480_ok : checkTreeNode 11 72 12 [1,3,9,10,0,8,6,0,5,2] [11] [] t164480 = true := by
  decide +kernel
def t164479 : CertTree := (.conflictDup 4 6 7 10)
theorem t164479_ok : checkTreeNode 11 72 12 [1,3,0,0,10,8,6,11,5,2] [9] [] t164479 = true := by
  decide +kernel
def t164478 : CertTree := (.branch false t193474 [(2,t193475),(7,t193476)])
theorem t164478_ok : checkTreeNode 11 72 12 [1,3,0,11,10,8,6,0,5,2] [9] [] t164478 = true := by
  dsimp only [t164478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193474_ok,t193475_ok,t193476_ok]
  decide +kernel
def t164477 : CertTree := (.conflictDup 1 3 5 7)
theorem t164477_ok : checkTreeNode 11 72 12 [1,3,11,0,10,8,6,0,5,2] [9] [] t164477 = true := by
  decide +kernel
def t164476 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164476_ok : checkTreeNode 11 72 12 [1,3,0,0,10,8,6,0,5,2] [11,9] [] t164476 = true := by
  decide +kernel
def t164475 : CertTree := (.dual 3 [(1,p 0x314a1c318818c2)] [])
theorem t164475_ok : checkTreeNode 11 72 12 [1,3,0,10,0,8,6,11,5,2] [9] [] t164475 = true := by
  decide +kernel
def t164474 : CertTree := (.branch false t193471 [(2,t193472),(7,t193473)])
theorem t164474_ok : checkTreeNode 11 72 12 [1,3,0,10,11,8,6,0,5,2] [9] [] t164474 = true := by
  dsimp only [t164474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193471_ok,t193472_ok,t193473_ok]
  decide +kernel
def t164473 : CertTree := (.conflictDup 1 3 5 7)
theorem t164473_ok : checkTreeNode 11 72 12 [1,3,11,10,0,8,6,0,5,2] [9] [] t164473 = true := by
  decide +kernel
def t164472 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164472_ok : checkTreeNode 11 72 12 [1,3,0,10,0,8,6,0,5,2] [11,9] [] t164472 = true := by
  decide +kernel
def t164471 : CertTree := (.branch false t193469 [(2,t193470)])
theorem t164471_ok : checkTreeNode 11 72 12 [1,3,0,10,8,11,6,9,5,2] [] [] t164471 = true := by
  dsimp only [t164471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193469_ok,t193470_ok]
  decide +kernel
def t164470 : CertTree := (.conflictDup 1 3 7 9)
theorem t164470_ok : checkTreeNode 11 72 12 [1,3,11,10,8,0,6,9,5,2] [] [] t164470 = true := by
  decide +kernel
def t164469 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t164469_ok : checkTreeNode 11 72 12 [1,3,0,10,8,0,6,9,5,2] [11] [] t164469 = true := by
  decide +kernel
def t164468 : CertTree := (.conflictDup 3 5 7 10)
theorem t164468_ok : checkTreeNode 11 72 12 [1,3,0,10,8,9,6,11,5,2] [] [] t164468 = true := by
  decide +kernel
def t164467 : CertTree := (.conflictDup 0 3 5 7)
theorem t164467_ok : checkTreeNode 11 72 12 [1,3,11,10,8,9,6,0,5,2] [] [] t164467 = true := by
  decide +kernel
def t164466 : CertTree := (.branch false t193466 [(2,t193467),(7,t193468)])
theorem t164466_ok : checkTreeNode 11 72 12 [1,3,0,10,8,9,6,0,5,2] [11] [] t164466 = true := by
  dsimp only [t164466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193466_ok,t193467_ok,t193468_ok]
  decide +kernel
def t164465 : CertTree := (.conflictDup 4 6 6 8)
theorem t164465_ok : checkTreeNode 11 72 12 [1,3,10,0,8,9,6,11,5,2] [] [] t164465 = true := by
  decide +kernel
def t164464 : CertTree := (.branch false t193464 [(7,t193465)])
theorem t164464_ok : checkTreeNode 11 72 12 [1,3,10,11,8,9,6,0,5,2] [] [] t164464 = true := by
  dsimp only [t164464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193464_ok,t193465_ok]
  decide +kernel
def t164463 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t164463_ok : checkTreeNode 11 72 12 [1,3,10,0,8,9,6,0,5,2] [11] [] t164463 = true := by
  decide +kernel
def t164462 : CertTree := (.conflictDup 4 6 6 8)
theorem t164462_ok : checkTreeNode 11 72 12 [1,3,0,0,8,9,6,11,5,2] [10] [] t164462 = true := by
  decide +kernel
def t164461 : CertTree := (.branch false t193461 [(2,t193462),(7,t193463)])
theorem t164461_ok : checkTreeNode 11 72 12 [1,3,0,11,8,9,6,0,5,2] [10] [] t164461 = true := by
  dsimp only [t164461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193461_ok,t193462_ok,t193463_ok]
  decide +kernel
def t164460 : CertTree := (.conflictDup 0 3 5 7)
theorem t164460_ok : checkTreeNode 11 72 12 [1,3,11,0,8,9,6,0,5,2] [10] [] t164460 = true := by
  decide +kernel
def t164459 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164459_ok : checkTreeNode 11 72 12 [1,3,0,0,8,9,6,0,5,2] [11,10] [] t164459 = true := by
  decide +kernel
def t164458 : CertTree := (.conflictDup 4 6 7 10)
theorem t164458_ok : checkTreeNode 11 72 12 [1,3,0,9,8,10,6,11,5,2] [] [] t164458 = true := by
  decide +kernel
def t164457 : CertTree := (.conflictDup 0 4 4 7)
theorem t164457_ok : checkTreeNode 11 72 12 [1,3,11,9,8,10,6,0,5,2] [] [] t164457 = true := by
  decide +kernel
def t164456 : CertTree := (.branch false t193458 [(2,t193459),(7,t193460)])
theorem t164456_ok : checkTreeNode 11 72 12 [1,3,0,9,8,10,6,0,5,2] [11] [] t164456 = true := by
  dsimp only [t164456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193458_ok,t193459_ok,t193460_ok]
  decide +kernel
def t164455 : CertTree := (.conflictDup 1 4 6 9)
theorem t164455_ok : checkTreeNode 11 72 12 [1,3,10,9,8,0,6,11,5,2] [] [] t164455 = true := by
  decide +kernel
def t164454 : CertTree := (.conflictDup 3 5 5 7)
theorem t164454_ok : checkTreeNode 11 72 12 [1,3,10,9,8,11,6,0,5,2] [] [] t164454 = true := by
  decide +kernel
def t164453 : CertTree := (.branch false t193455 [(5,t193456),(7,t193457)])
theorem t164453_ok : checkTreeNode 11 72 12 [1,3,10,9,8,0,6,0,5,2] [11] [] t164453 = true := by
  dsimp only [t164453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193455_ok,t193456_ok,t193457_ok]
  decide +kernel
def t164452 : CertTree := (.conflictDup 3 5 6 8)
theorem t164452_ok : checkTreeNode 11 72 12 [1,3,0,9,8,0,6,11,5,2] [10] [] t164452 = true := by
  decide +kernel
def t164451 : CertTree := (.conflictDup 3 5 5 7)
theorem t164451_ok : checkTreeNode 11 72 12 [1,3,0,9,8,11,6,0,5,2] [10] [] t164451 = true := by
  decide +kernel
def t164450 : CertTree := (.branch false t193452 [(5,t193453),(7,t193454)])
theorem t164450_ok : checkTreeNode 11 72 12 [1,3,11,9,8,0,6,0,5,2] [10] [] t164450 = true := by
  dsimp only [t164450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193452_ok,t193453_ok,t193454_ok]
  decide +kernel
def t164449 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164449_ok : checkTreeNode 11 72 12 [1,3,0,9,8,0,6,0,5,2] [11,10] [] t164449 = true := by
  decide +kernel
def t164448 : CertTree := (.conflictDup 5 7 7 10)
theorem t164448_ok : checkTreeNode 11 72 12 [1,3,9,0,8,11,6,10,5,2] [] [] t164448 = true := by
  decide +kernel
def t164447 : CertTree := (.conflictDup 1 4 6 10)
theorem t164447_ok : checkTreeNode 11 72 12 [1,3,9,11,8,0,6,10,5,2] [] [] t164447 = true := by
  decide +kernel
def t164446 : CertTree := (.dual 5000 [(769,p 0x44731458a41842082102),(385,p 0x3c63142108)] [])
theorem t164446_ok : checkTreeNode 11 72 12 [1,3,9,0,8,0,6,10,5,2] [11] [] t164446 = true := by
  decide +kernel
def t164445 : CertTree := (.conflictDup 4 6 7 10)
theorem t164445_ok : checkTreeNode 11 72 12 [1,3,9,0,8,10,6,11,5,2] [] [] t164445 = true := by
  decide +kernel
def t164444 : CertTree := (.conflictDup 0 4 4 7)
theorem t164444_ok : checkTreeNode 11 72 12 [1,3,9,11,8,10,6,0,5,2] [] [] t164444 = true := by
  decide +kernel
def t164443 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t164443_ok : checkTreeNode 11 72 12 [1,3,9,0,8,10,6,0,5,2] [11] [] t164443 = true := by
  decide +kernel
def t164442 : CertTree := (.conflictDup 3 5 7 10)
theorem t164442_ok : checkTreeNode 11 72 12 [1,3,9,10,8,0,6,11,5,2] [] [] t164442 = true := by
  decide +kernel
def t164441 : CertTree := (.conflictDup 2 4 4 6)
theorem t164441_ok : checkTreeNode 11 72 12 [1,3,9,10,8,11,6,0,5,2] [] [] t164441 = true := by
  decide +kernel
def t164440 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t164440_ok : checkTreeNode 11 72 12 [1,3,9,10,8,0,6,0,5,2] [11] [] t164440 = true := by
  decide +kernel
def t164439 : CertTree := (.conflictDup 4 6 7 10)
theorem t164439_ok : checkTreeNode 11 72 12 [1,3,0,0,8,10,6,11,5,2] [9] [] t164439 = true := by
  decide +kernel
def t164438 : CertTree := (.branch false t193449 [(2,t193450),(7,t193451)])
theorem t164438_ok : checkTreeNode 11 72 12 [1,3,0,11,8,10,6,0,5,2] [9] [] t164438 = true := by
  dsimp only [t164438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193449_ok,t193450_ok,t193451_ok]
  decide +kernel
def t164437 : CertTree := (.branch false t193446 [(3,t193447),(7,t193448)])
theorem t164437_ok : checkTreeNode 11 72 12 [1,3,11,0,8,10,6,0,5,2] [9] [] t164437 = true := by
  dsimp only [t164437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193446_ok,t193447_ok,t193448_ok]
  decide +kernel
def t164436 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t164436_ok : checkTreeNode 11 72 12 [1,3,0,0,8,10,6,0,5,2] [11,9] [] t164436 = true := by
  decide +kernel
def t164435 : CertTree := (.conflictDup 3 5 7 10)
theorem t164435_ok : checkTreeNode 11 72 12 [1,3,0,10,8,0,6,11,5,2] [9] [] t164435 = true := by
  decide +kernel
def t164434 : CertTree := (.branch false t193443 [(2,t193444),(7,t193445)])
theorem t164434_ok : checkTreeNode 11 72 12 [1,3,0,10,8,11,6,0,5,2] [9] [] t164434 = true := by
  dsimp only [t164434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193443_ok,t193444_ok,t193445_ok]
  decide +kernel
def t164433 : CertTree := (.branch false t193440 [(5,t193441),(7,t193442)])
theorem t164433_ok : checkTreeNode 11 72 12 [1,3,11,10,8,0,6,0,5,2] [9] [] t164433 = true := by
  dsimp only [t164433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193440_ok,t193441_ok,t193442_ok]
  decide +kernel
def t164432 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164432_ok : checkTreeNode 11 72 12 [1,3,0,10,8,0,6,0,5,2] [11,9] [] t164432 = true := by
  decide +kernel
def t164431 : CertTree := (.branch false t193438 [(2,t193439)])
theorem t164431_ok : checkTreeNode 11 72 12 [1,3,0,8,10,11,6,9,5,2] [] [] t164431 = true := by
  dsimp only [t164431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193438_ok,t193439_ok]
  decide +kernel
def t164430 : CertTree := (.conflictDup 1 3 7 9)
theorem t164430_ok : checkTreeNode 11 72 12 [1,3,11,8,10,0,6,9,5,2] [] [] t164430 = true := by
  decide +kernel
def t164429 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t164429_ok : checkTreeNode 11 72 12 [1,3,0,8,10,0,6,9,5,2] [11] [] t164429 = true := by
  decide +kernel
def t164428 : CertTree := (.conflictDup 3 5 7 10)
theorem t164428_ok : checkTreeNode 11 72 12 [1,3,0,8,10,9,6,11,5,2] [] [] t164428 = true := by
  decide +kernel
def t164427 : CertTree := (.conflictDup 0 3 5 7)
theorem t164427_ok : checkTreeNode 11 72 12 [1,3,11,8,10,9,6,0,5,2] [] [] t164427 = true := by
  decide +kernel
def t164426 : CertTree := (.branch false t193435 [(2,t193436),(7,t193437)])
theorem t164426_ok : checkTreeNode 11 72 12 [1,3,0,8,10,9,6,0,5,2] [11] [] t164426 = true := by
  dsimp only [t164426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193435_ok,t193436_ok,t193437_ok]
  decide +kernel
def t164425 : CertTree := (.conflictDup 2 4 7 10)
theorem t164425_ok : checkTreeNode 11 72 12 [1,3,10,8,0,9,6,11,5,2] [] [] t164425 = true := by
  decide +kernel
def t164424 : CertTree := (.branch false t193433 [(7,t193434)])
theorem t164424_ok : checkTreeNode 11 72 12 [1,3,10,8,11,9,6,0,5,2] [] [] t164424 = true := by
  dsimp only [t164424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193433_ok,t193434_ok]
  decide +kernel
def t164423 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t164423_ok : checkTreeNode 11 72 12 [1,3,10,8,0,9,6,0,5,2] [11] [] t164423 = true := by
  decide +kernel
def t164422 : CertTree := (.branch false t193430 [(2,t193431),(4,t193432)])
theorem t164422_ok : checkTreeNode 11 72 12 [1,3,0,8,0,9,6,11,5,2] [10] [] t164422 = true := by
  dsimp only [t164422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193430_ok,t193431_ok,t193432_ok]
  decide +kernel
def t164421 : CertTree := (.branch false t193427 [(2,t193428),(7,t193429)])
theorem t164421_ok : checkTreeNode 11 72 12 [1,3,0,8,11,9,6,0,5,2] [10] [] t164421 = true := by
  dsimp only [t164421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193427_ok,t193428_ok,t193429_ok]
  decide +kernel
def t164420 : CertTree := (.conflictDup 0 3 5 7)
theorem t164420_ok : checkTreeNode 11 72 12 [1,3,11,8,0,9,6,0,5,2] [10] [] t164420 = true := by
  decide +kernel
def t164419 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164419_ok : checkTreeNode 11 72 12 [1,3,0,8,0,9,6,0,5,2] [11,10] [] t164419 = true := by
  decide +kernel
def t164418 : CertTree := (.conflictDup 5 7 7 9)
theorem t164418_ok : checkTreeNode 11 72 12 [1,3,0,8,9,10,6,11,5,2] [] [] t164418 = true := by
  decide +kernel
def t164417 : CertTree := (.conflictDup 2 4 4 6)
theorem t164417_ok : checkTreeNode 11 72 12 [1,3,11,8,9,10,6,0,5,2] [] [] t164417 = true := by
  decide +kernel
def t164416 : CertTree := (.branch false t193424 [(2,t193425),(7,t193426)])
theorem t164416_ok : checkTreeNode 11 72 12 [1,3,0,8,9,10,6,0,5,2] [11] [] t164416 = true := by
  dsimp only [t164416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193424_ok,t193425_ok,t193426_ok]
  decide +kernel
def t164415 : CertTree := (.conflictDup 2 4 7 10)
theorem t164415_ok : checkTreeNode 11 72 12 [1,3,10,8,9,0,6,11,5,2] [] [] t164415 = true := by
  decide +kernel
def t164414 : CertTree := (.conflictDup 3 5 5 7)
theorem t164414_ok : checkTreeNode 11 72 12 [1,3,10,8,9,11,6,0,5,2] [] [] t164414 = true := by
  decide +kernel
def t164413 : CertTree := (.branch false t193421 [(5,t193422),(7,t193423)])
theorem t164413_ok : checkTreeNode 11 72 12 [1,3,10,8,9,0,6,0,5,2] [11] [] t164413 = true := by
  dsimp only [t164413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193421_ok,t193422_ok,t193423_ok]
  decide +kernel
def t164412 : CertTree := (.conflictDup 3 5 6 8)
theorem t164412_ok : checkTreeNode 11 72 12 [1,3,0,8,9,0,6,11,5,2] [10] [] t164412 = true := by
  decide +kernel
def t164411 : CertTree := (.conflictDup 3 5 5 7)
theorem t164411_ok : checkTreeNode 11 72 12 [1,3,0,8,9,11,6,0,5,2] [10] [] t164411 = true := by
  decide +kernel
def t164410 : CertTree := (.branch false t193418 [(5,t193419),(7,t193420)])
theorem t164410_ok : checkTreeNode 11 72 12 [1,3,11,8,9,0,6,0,5,2] [10] [] t164410 = true := by
  dsimp only [t164410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193418_ok,t193419_ok,t193420_ok]
  decide +kernel
def t164409 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164409_ok : checkTreeNode 11 72 12 [1,3,0,8,9,0,6,0,5,2] [11,10] [] t164409 = true := by
  decide +kernel
def t164408 : CertTree := (.conflictDup 5 7 7 9)
theorem t164408_ok : checkTreeNode 11 72 12 [1,3,9,8,0,10,6,11,5,2] [] [] t164408 = true := by
  decide +kernel
def t164407 : CertTree := (.conflictDup 0 4 4 6)
theorem t164407_ok : checkTreeNode 11 72 12 [1,3,9,8,11,10,6,0,5,2] [] [] t164407 = true := by
  decide +kernel
def t164406 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t164406_ok : checkTreeNode 11 72 12 [1,3,9,8,0,10,6,0,5,2] [11] [] t164406 = true := by
  decide +kernel
def t164405 : CertTree := (.conflictDup 3 5 7 10)
theorem t164405_ok : checkTreeNode 11 72 12 [1,3,9,8,10,0,6,11,5,2] [] [] t164405 = true := by
  decide +kernel
def t164404 : CertTree := (.conflictDup 2 4 5 7)
theorem t164404_ok : checkTreeNode 11 72 12 [1,3,9,8,10,11,6,0,5,2] [] [] t164404 = true := by
  decide +kernel
def t164403 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t164403_ok : checkTreeNode 11 72 12 [1,3,9,8,10,0,6,0,5,2] [11] [] t164403 = true := by
  decide +kernel
def t164402 : CertTree := (.conflictDup 5 7 7 9)
theorem t164402_ok : checkTreeNode 11 72 12 [1,3,0,8,0,10,6,11,5,2] [9] [] t164402 = true := by
  decide +kernel
def t164401 : CertTree := (.branch false t193415 [(2,t193416),(7,t193417)])
theorem t164401_ok : checkTreeNode 11 72 12 [1,3,0,8,11,10,6,0,5,2] [9] [] t164401 = true := by
  dsimp only [t164401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193415_ok,t193416_ok,t193417_ok]
  decide +kernel
def t164400 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t164400_ok : checkTreeNode 11 72 12 [1,3,11,8,0,10,6,0,5,2] [9] [] t164400 = true := by
  decide +kernel
def t164399 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164399_ok : checkTreeNode 11 72 12 [1,3,0,8,0,10,6,0,5,2] [11,9] [] t164399 = true := by
  decide +kernel
def t164398 : CertTree := (.conflictDup 3 5 7 10)
theorem t164398_ok : checkTreeNode 11 72 12 [1,3,0,8,10,0,6,11,5,2] [9] [] t164398 = true := by
  decide +kernel
def t164397 : CertTree := (.branch false t193412 [(2,t193413),(7,t193414)])
theorem t164397_ok : checkTreeNode 11 72 12 [1,3,0,8,10,11,6,0,5,2] [9] [] t164397 = true := by
  dsimp only [t164397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193412_ok,t193413_ok,t193414_ok]
  decide +kernel
def t164396 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t164396_ok : checkTreeNode 11 72 12 [1,3,11,8,10,0,6,0,5,2] [9] [] t164396 = true := by
  decide +kernel
def t164395 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164395_ok : checkTreeNode 11 72 12 [1,3,0,8,10,0,6,0,5,2] [11,9] [] t164395 = true := by
  decide +kernel
def t164394 : CertTree := (.advance 0 3 t193411)
theorem t164394_ok : checkTreeNode 11 72 12 [1,3,8,0,10,9,6,0,5,2] [] [] t164394 = true := by
  dsimp only [t164394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193411_ok]
  decide +kernel
def t164393 : CertTree := (.advance 0 3 t193410)
theorem t164393_ok : checkTreeNode 11 72 12 [1,3,8,10,0,9,6,0,5,2] [] [] t164393 = true := by
  dsimp only [t164393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193410_ok]
  decide +kernel
def t164392 : CertTree := (.advance 0 3 t193409)
theorem t164392_ok : checkTreeNode 11 72 12 [1,3,8,0,9,0,6,10,5,2] [] [] t164392 = true := by
  dsimp only [t164392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193409_ok]
  decide +kernel
def t164391 : CertTree := (.advance 0 3 t193408)
theorem t164391_ok : checkTreeNode 11 72 12 [1,3,8,0,9,10,6,0,5,2] [] [] t164391 = true := by
  dsimp only [t164391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193408_ok]
  decide +kernel
def t164390 : CertTree := (.advance 0 3 t193407)
theorem t164390_ok : checkTreeNode 11 72 12 [1,3,8,10,9,0,6,0,5,2] [] [] t164390 = true := by
  dsimp only [t164390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193407_ok]
  decide +kernel
def t164389 : CertTree := (.advance 0 3 t193406)
theorem t164389_ok : checkTreeNode 11 72 12 [1,3,8,9,0,10,6,0,5,2] [] [] t164389 = true := by
  dsimp only [t164389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193406_ok]
  decide +kernel
def t164388 : CertTree := (.advance 0 3 t193405)
theorem t164388_ok : checkTreeNode 11 72 12 [1,3,8,9,10,0,6,0,5,2] [] [] t164388 = true := by
  dsimp only [t164388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193405_ok]
  decide +kernel
def t127920 : CertTree := (.conflictDup 4 6 6 9)
theorem t127920_ok : checkTreeNode 11 72 11 [1,3,0,0,9,10,6,8,5,2] [] [] t127920 = true := by
  decide +kernel
def t127919 : CertTree := (.conflictDup 3 5 6 9)
theorem t127919_ok : checkTreeNode 11 72 11 [1,3,0,10,9,0,6,8,5,2] [] [] t127919 = true := by
  decide +kernel
def t127918 : CertTree := (.conflictDup 1 3 7 9)
theorem t127918_ok : checkTreeNode 11 72 11 [1,3,10,0,9,0,6,8,5,2] [] [] t127918 = true := by
  decide +kernel
def t127917 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127917_ok : checkTreeNode 11 72 11 [1,3,0,0,9,0,6,8,5,2] [10] [] t127917 = true := by
  decide +kernel
def t127916 : CertTree := (.branch false t164503 [(2,t164504),(4,t164505)])
theorem t127916_ok : checkTreeNode 11 72 11 [1,3,0,9,0,10,6,8,5,2] [] [] t127916 = true := by
  dsimp only [t127916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164503_ok,t164504_ok,t164505_ok]
  decide +kernel
def t127915 : CertTree := (.conflictDup 3 5 6 9)
theorem t127915_ok : checkTreeNode 11 72 11 [1,3,0,9,10,0,6,8,5,2] [] [] t127915 = true := by
  decide +kernel
def t127914 : CertTree := (.conflictDup 1 3 7 9)
theorem t127914_ok : checkTreeNode 11 72 11 [1,3,10,9,0,0,6,8,5,2] [] [] t127914 = true := by
  decide +kernel
def t127913 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127913_ok : checkTreeNode 11 72 11 [1,3,0,9,0,0,6,8,5,2] [10] [] t127913 = true := by
  decide +kernel
def t127912 : CertTree := (.conflictDup 4 6 7 10)
theorem t127912_ok : checkTreeNode 11 72 11 [1,3,0,0,9,8,6,10,5,2] [] [] t127912 = true := by
  decide +kernel
def t127911 : CertTree := (.branch false t164500 [(2,t164501),(7,t164502)])
theorem t127911_ok : checkTreeNode 11 72 11 [1,3,0,10,9,8,6,0,5,2] [] [] t127911 = true := by
  dsimp only [t127911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164500_ok,t164501_ok,t164502_ok]
  decide +kernel
def t127910 : CertTree := (.conflictDup 0 3 5 7)
theorem t127910_ok : checkTreeNode 11 72 11 [1,3,10,0,9,8,6,0,5,2] [] [] t127910 = true := by
  decide +kernel
def t127909 : CertTree := (.branch false t164496 [(2,t164497),(3,t164498),(7,t164499)])
theorem t127909_ok : checkTreeNode 11 72 11 [1,3,0,0,9,8,6,0,5,2] [10] [] t127909 = true := by
  dsimp only [t127909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164496_ok,t164497_ok,t164498_ok,t164499_ok]
  decide +kernel
def t127908 : CertTree := (.branch false t164493 [(2,t164494),(4,t164495)])
theorem t127908_ok : checkTreeNode 11 72 11 [1,3,0,9,0,8,6,10,5,2] [] [] t127908 = true := by
  dsimp only [t127908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164493_ok,t164494_ok,t164495_ok]
  decide +kernel
def t127907 : CertTree := (.branch false t164490 [(2,t164491),(7,t164492)])
theorem t127907_ok : checkTreeNode 11 72 11 [1,3,0,9,10,8,6,0,5,2] [] [] t127907 = true := by
  dsimp only [t127907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164490_ok,t164491_ok,t164492_ok]
  decide +kernel
def t127906 : CertTree := (.conflictDup 0 3 5 7)
theorem t127906_ok : checkTreeNode 11 72 11 [1,3,10,9,0,8,6,0,5,2] [] [] t127906 = true := by
  decide +kernel
def t127905 : CertTree := (.branch false t164486 [(2,t164487),(4,t164488),(7,t164489)])
theorem t127905_ok : checkTreeNode 11 72 11 [1,3,0,9,0,8,6,0,5,2] [10] [] t127905 = true := by
  dsimp only [t127905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164486_ok,t164487_ok,t164488_ok,t164489_ok]
  decide +kernel
def t127904 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t127904_ok : checkTreeNode 11 72 11 [1,3,9,0,0,8,6,10,5,2] [] [] t127904 = true := by
  decide +kernel
def t127903 : CertTree := (.branch false t164483 [(3,t164484),(7,t164485)])
theorem t127903_ok : checkTreeNode 11 72 11 [1,3,9,0,10,8,6,0,5,2] [] [] t127903 = true := by
  dsimp only [t127903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164483_ok,t164484_ok,t164485_ok]
  decide +kernel
def t127902 : CertTree := (.branch false t164480 [(4,t164481),(7,t164482)])
theorem t127902_ok : checkTreeNode 11 72 11 [1,3,9,10,0,8,6,0,5,2] [] [] t127902 = true := by
  dsimp only [t127902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164480_ok,t164481_ok,t164482_ok]
  decide +kernel
def t127901 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t127901_ok : checkTreeNode 11 72 11 [1,3,9,0,0,8,6,0,5,2] [10] [] t127901 = true := by
  decide +kernel
def t127900 : CertTree := (.dual 4 [(1,p 0x3cb24318818c2)] [])
theorem t127900_ok : checkTreeNode 11 72 11 [1,3,0,0,0,8,6,10,5,2] [9] [] t127900 = true := by
  decide +kernel
def t127899 : CertTree := (.branch false t164476 [(2,t164477),(3,t164478),(7,t164479)])
theorem t127899_ok : checkTreeNode 11 72 11 [1,3,0,0,10,8,6,0,5,2] [9] [] t127899 = true := by
  dsimp only [t127899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164476_ok,t164477_ok,t164478_ok,t164479_ok]
  decide +kernel
def t127898 : CertTree := (.branch false t164472 [(2,t164473),(4,t164474),(7,t164475)])
theorem t127898_ok : checkTreeNode 11 72 11 [1,3,0,10,0,8,6,0,5,2] [9] [] t127898 = true := by
  dsimp only [t127898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164472_ok,t164473_ok,t164474_ok,t164475_ok]
  decide +kernel
def t127897 : CertTree := (.conflictDup 0 3 5 7)
theorem t127897_ok : checkTreeNode 11 72 11 [1,3,10,0,0,8,6,0,5,2] [9] [] t127897 = true := by
  decide +kernel
def t127896 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t127896_ok : checkTreeNode 11 72 11 [1,3,0,0,0,8,6,0,5,2] [10,9] [] t127896 = true := by
  decide +kernel
def t127895 : CertTree := (.conflictDup 5 7 7 10)
theorem t127895_ok : checkTreeNode 11 72 11 [1,3,0,0,8,10,6,9,5,2] [] [] t127895 = true := by
  decide +kernel
def t127894 : CertTree := (.branch false t164469 [(2,t164470),(5,t164471)])
theorem t127894_ok : checkTreeNode 11 72 11 [1,3,0,10,8,0,6,9,5,2] [] [] t127894 = true := by
  dsimp only [t127894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164469_ok,t164470_ok,t164471_ok]
  decide +kernel
def t127893 : CertTree := (.conflictDup 0 3 7 9)
theorem t127893_ok : checkTreeNode 11 72 11 [1,3,10,0,8,0,6,9,5,2] [] [] t127893 = true := by
  decide +kernel
def t127892 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t127892_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,6,9,5,2] [10] [] t127892 = true := by
  decide +kernel
def t127891 : CertTree := (.conflictDup 4 6 7 10)
theorem t127891_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,6,10,5,2] [] [] t127891 = true := by
  decide +kernel
def t127890 : CertTree := (.branch false t164466 [(2,t164467),(7,t164468)])
theorem t127890_ok : checkTreeNode 11 72 11 [1,3,0,10,8,9,6,0,5,2] [] [] t127890 = true := by
  dsimp only [t127890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164466_ok,t164467_ok,t164468_ok]
  decide +kernel
def t127889 : CertTree := (.branch false t164463 [(3,t164464),(7,t164465)])
theorem t127889_ok : checkTreeNode 11 72 11 [1,3,10,0,8,9,6,0,5,2] [] [] t127889 = true := by
  dsimp only [t127889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164463_ok,t164464_ok,t164465_ok]
  decide +kernel
def t127888 : CertTree := (.branch false t164459 [(2,t164460),(3,t164461),(7,t164462)])
theorem t127888_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,6,0,5,2] [10] [] t127888 = true := by
  dsimp only [t127888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164459_ok,t164460_ok,t164461_ok,t164462_ok]
  decide +kernel
def t127887 : CertTree := (.conflictDup 3 5 7 10)
theorem t127887_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,6,10,5,2] [] [] t127887 = true := by
  decide +kernel
def t127886 : CertTree := (.branch false t164456 [(2,t164457),(7,t164458)])
theorem t127886_ok : checkTreeNode 11 72 11 [1,3,0,9,8,10,6,0,5,2] [] [] t127886 = true := by
  dsimp only [t127886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164456_ok,t164457_ok,t164458_ok]
  decide +kernel
def t127885 : CertTree := (.branch false t164453 [(5,t164454),(7,t164455)])
theorem t127885_ok : checkTreeNode 11 72 11 [1,3,10,9,8,0,6,0,5,2] [] [] t127885 = true := by
  dsimp only [t127885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164453_ok,t164454_ok,t164455_ok]
  decide +kernel
def t127884 : CertTree := (.branch false t164449 [(2,t164450),(5,t164451),(7,t164452)])
theorem t127884_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,6,0,5,2] [10] [] t127884 = true := by
  dsimp only [t127884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164449_ok,t164450_ok,t164451_ok,t164452_ok]
  decide +kernel
def t127883 : CertTree := (.branch false t164446 [(3,t164447),(5,t164448)])
theorem t127883_ok : checkTreeNode 11 72 11 [1,3,9,0,8,0,6,10,5,2] [] [] t127883 = true := by
  dsimp only [t127883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164446_ok,t164447_ok,t164448_ok]
  decide +kernel
def t127882 : CertTree := (.branch false t164443 [(3,t164444),(7,t164445)])
theorem t127882_ok : checkTreeNode 11 72 11 [1,3,9,0,8,10,6,0,5,2] [] [] t127882 = true := by
  dsimp only [t127882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164443_ok,t164444_ok,t164445_ok]
  decide +kernel
def t127881 : CertTree := (.branch false t164440 [(5,t164441),(7,t164442)])
theorem t127881_ok : checkTreeNode 11 72 11 [1,3,9,10,8,0,6,0,5,2] [] [] t127881 = true := by
  dsimp only [t127881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164440_ok,t164441_ok,t164442_ok]
  decide +kernel
def t127880 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127880_ok : checkTreeNode 11 72 11 [1,3,9,0,8,0,6,0,5,2] [10] [] t127880 = true := by
  decide +kernel
def t127879 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t127879_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,6,10,5,2] [9] [] t127879 = true := by
  decide +kernel
def t127878 : CertTree := (.branch false t164436 [(2,t164437),(3,t164438),(7,t164439)])
theorem t127878_ok : checkTreeNode 11 72 11 [1,3,0,0,8,10,6,0,5,2] [9] [] t127878 = true := by
  dsimp only [t127878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164436_ok,t164437_ok,t164438_ok,t164439_ok]
  decide +kernel
def t127877 : CertTree := (.branch false t164432 [(2,t164433),(5,t164434),(7,t164435)])
theorem t127877_ok : checkTreeNode 11 72 11 [1,3,0,10,8,0,6,0,5,2] [9] [] t127877 = true := by
  dsimp only [t127877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164432_ok,t164433_ok,t164434_ok,t164435_ok]
  decide +kernel
def t127876 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127876_ok : checkTreeNode 11 72 11 [1,3,10,0,8,0,6,0,5,2] [9] [] t127876 = true := by
  decide +kernel
def t127875 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t127875_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,6,0,5,2] [10,9] [] t127875 = true := by
  decide +kernel
def t127874 : CertTree := (.conflictDup 5 7 7 10)
theorem t127874_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,6,9,5,2] [] [] t127874 = true := by
  decide +kernel
def t127873 : CertTree := (.branch false t164429 [(2,t164430),(5,t164431)])
theorem t127873_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,6,9,5,2] [] [] t127873 = true := by
  dsimp only [t127873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164429_ok,t164430_ok,t164431_ok]
  decide +kernel
def t127872 : CertTree := (.conflictDup 0 3 7 9)
theorem t127872_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,6,9,5,2] [] [] t127872 = true := by
  decide +kernel
def t127871 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127871_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,6,9,5,2] [10] [] t127871 = true := by
  decide +kernel
def t127870 : CertTree := (.conflictDup 5 7 7 9)
theorem t127870_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,6,10,5,2] [] [] t127870 = true := by
  decide +kernel
def t127869 : CertTree := (.branch false t164426 [(2,t164427),(7,t164428)])
theorem t127869_ok : checkTreeNode 11 72 11 [1,3,0,8,10,9,6,0,5,2] [] [] t127869 = true := by
  dsimp only [t127869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164426_ok,t164427_ok,t164428_ok]
  decide +kernel
def t127868 : CertTree := (.branch false t164423 [(4,t164424),(7,t164425)])
theorem t127868_ok : checkTreeNode 11 72 11 [1,3,10,8,0,9,6,0,5,2] [] [] t127868 = true := by
  dsimp only [t127868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164423_ok,t164424_ok,t164425_ok]
  decide +kernel
def t127867 : CertTree := (.branch false t164419 [(2,t164420),(4,t164421),(7,t164422)])
theorem t127867_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,6,0,5,2] [10] [] t127867 = true := by
  dsimp only [t127867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164419_ok,t164420_ok,t164421_ok,t164422_ok]
  decide +kernel
def t127866 : CertTree := (.conflictDup 3 5 7 10)
theorem t127866_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,6,10,5,2] [] [] t127866 = true := by
  decide +kernel
def t127865 : CertTree := (.branch false t164416 [(2,t164417),(7,t164418)])
theorem t127865_ok : checkTreeNode 11 72 11 [1,3,0,8,9,10,6,0,5,2] [] [] t127865 = true := by
  dsimp only [t127865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164416_ok,t164417_ok,t164418_ok]
  decide +kernel
def t127864 : CertTree := (.branch false t164413 [(5,t164414),(7,t164415)])
theorem t127864_ok : checkTreeNode 11 72 11 [1,3,10,8,9,0,6,0,5,2] [] [] t127864 = true := by
  dsimp only [t127864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164413_ok,t164414_ok,t164415_ok]
  decide +kernel
def t127863 : CertTree := (.branch false t164409 [(2,t164410),(5,t164411),(7,t164412)])
theorem t127863_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,6,0,5,2] [10] [] t127863 = true := by
  dsimp only [t127863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164409_ok,t164410_ok,t164411_ok,t164412_ok]
  decide +kernel
def t127862 : CertTree := (.conflictDup 2 4 7 10)
theorem t127862_ok : checkTreeNode 11 72 11 [1,3,9,8,0,0,6,10,5,2] [] [] t127862 = true := by
  decide +kernel
def t127861 : CertTree := (.branch false t164406 [(4,t164407),(7,t164408)])
theorem t127861_ok : checkTreeNode 11 72 11 [1,3,9,8,0,10,6,0,5,2] [] [] t127861 = true := by
  dsimp only [t127861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164406_ok,t164407_ok,t164408_ok]
  decide +kernel
def t127860 : CertTree := (.branch false t164403 [(5,t164404),(7,t164405)])
theorem t127860_ok : checkTreeNode 11 72 11 [1,3,9,8,10,0,6,0,5,2] [] [] t127860 = true := by
  dsimp only [t127860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164403_ok,t164404_ok,t164405_ok]
  decide +kernel
def t127859 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t127859_ok : checkTreeNode 11 72 11 [1,3,9,8,0,0,6,0,5,2] [10] [] t127859 = true := by
  decide +kernel
def t127858 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127858_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,6,10,5,2] [9] [] t127858 = true := by
  decide +kernel
def t127857 : CertTree := (.branch false t164399 [(2,t164400),(4,t164401),(7,t164402)])
theorem t127857_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,6,0,5,2] [9] [] t127857 = true := by
  dsimp only [t127857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164399_ok,t164400_ok,t164401_ok,t164402_ok]
  decide +kernel
def t127856 : CertTree := (.branch false t164395 [(2,t164396),(5,t164397),(7,t164398)])
theorem t127856_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,6,0,5,2] [9] [] t127856 = true := by
  dsimp only [t127856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164395_ok,t164396_ok,t164397_ok,t164398_ok]
  decide +kernel
def t127855 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t127855_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,6,0,5,2] [9] [] t127855 = true := by
  decide +kernel
def t127854 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t127854_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,6,0,5,2] [10,9] [] t127854 = true := by
  decide +kernel
def t127853 : CertTree := (.conflictDup 5 7 7 9)
theorem t127853_ok : checkTreeNode 11 72 11 [1,3,8,0,0,9,6,10,5,2] [] [] t127853 = true := by
  decide +kernel
def t127852 : CertTree := (.advance 1 3 t164394)
theorem t127852_ok : checkTreeNode 11 72 11 [1,3,8,0,10,9,6,0,5,2] [] [] t127852 = true := by
  dsimp only [t127852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164394_ok]
  decide +kernel
def t127851 : CertTree := (.advance 1 3 t164393)
theorem t127851_ok : checkTreeNode 11 72 11 [1,3,8,10,0,9,6,0,5,2] [] [] t127851 = true := by
  dsimp only [t127851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164393_ok]
  decide +kernel
def t127850 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t127850_ok : checkTreeNode 11 72 11 [1,3,8,0,0,9,6,0,5,2] [10] [] t127850 = true := by
  decide +kernel
def t127849 : CertTree := (.advance 1 3 t164392)
theorem t127849_ok : checkTreeNode 11 72 11 [1,3,8,0,9,0,6,10,5,2] [] [] t127849 = true := by
  dsimp only [t127849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164392_ok]
  decide +kernel
def t127848 : CertTree := (.advance 1 3 t164391)
theorem t127848_ok : checkTreeNode 11 72 11 [1,3,8,0,9,10,6,0,5,2] [] [] t127848 = true := by
  dsimp only [t127848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164391_ok]
  decide +kernel
def t127847 : CertTree := (.advance 1 3 t164390)
theorem t127847_ok : checkTreeNode 11 72 11 [1,3,8,10,9,0,6,0,5,2] [] [] t127847 = true := by
  dsimp only [t127847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164390_ok]
  decide +kernel
def t127846 : CertTree := (.dual 2 [(2,p 0x63182108)] [])
theorem t127846_ok : checkTreeNode 11 72 11 [1,3,8,0,9,0,6,0,5,2] [10] [] t127846 = true := by
  decide +kernel
def t127845 : CertTree := (.conflictDup 2 4 7 10)
theorem t127845_ok : checkTreeNode 11 72 11 [1,3,8,9,0,0,6,10,5,2] [] [] t127845 = true := by
  decide +kernel
def t127844 : CertTree := (.advance 1 3 t164389)
theorem t127844_ok : checkTreeNode 11 72 11 [1,3,8,9,0,10,6,0,5,2] [] [] t127844 = true := by
  dsimp only [t127844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164389_ok]
  decide +kernel
def t127843 : CertTree := (.advance 1 3 t164388)
theorem t127843_ok : checkTreeNode 11 72 11 [1,3,8,9,10,0,6,0,5,2] [] [] t127843 = true := by
  dsimp only [t127843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164388_ok]
  decide +kernel
def t127842 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t127842_ok : checkTreeNode 11 72 11 [1,3,8,9,0,0,6,0,5,2] [10] [] t127842 = true := by
  decide +kernel
def t88446 : CertTree := (.conflictDup 5 7 7 10)
theorem t88446_ok : checkTreeNode 11 72 10 [1,3,0,0,0,9,6,8,5,2] [] [] t88446 = true := by
  decide +kernel
def t88445 : CertTree := (.branch false t127917 [(2,t127918),(3,t127919),(5,t127920)])
theorem t88445_ok : checkTreeNode 11 72 10 [1,3,0,0,9,0,6,8,5,2] [] [] t88445 = true := by
  dsimp only [t88445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127917_ok,t127918_ok,t127919_ok,t127920_ok]
  decide +kernel
def t88444 : CertTree := (.branch false t127913 [(2,t127914),(4,t127915),(5,t127916)])
theorem t88444_ok : checkTreeNode 11 72 10 [1,3,0,9,0,0,6,8,5,2] [] [] t88444 = true := by
  dsimp only [t88444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127913_ok,t127914_ok,t127915_ok,t127916_ok]
  decide +kernel
def t88443 : CertTree := (.conflictDup 0 3 7 9)
theorem t88443_ok : checkTreeNode 11 72 10 [1,3,9,0,0,0,6,8,5,2] [] [] t88443 = true := by
  decide +kernel
def t88442 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t88442_ok : checkTreeNode 11 72 10 [1,3,0,0,0,0,6,8,5,2] [9] [] t88442 = true := by
  decide +kernel
def t88441 : CertTree := (.conflictDup 5 7 7 9)
theorem t88441_ok : checkTreeNode 11 72 10 [1,3,0,0,0,8,6,9,5,2] [] [] t88441 = true := by
  decide +kernel
def t88440 : CertTree := (.branch false t127909 [(2,t127910),(3,t127911),(7,t127912)])
theorem t88440_ok : checkTreeNode 11 72 10 [1,3,0,0,9,8,6,0,5,2] [] [] t88440 = true := by
  dsimp only [t88440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127909_ok,t127910_ok,t127911_ok,t127912_ok]
  decide +kernel
def t88439 : CertTree := (.branch false t127905 [(2,t127906),(4,t127907),(7,t127908)])
theorem t88439_ok : checkTreeNode 11 72 10 [1,3,0,9,0,8,6,0,5,2] [] [] t88439 = true := by
  dsimp only [t88439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127905_ok,t127906_ok,t127907_ok,t127908_ok]
  decide +kernel
def t88438 : CertTree := (.branch false t127901 [(3,t127902),(4,t127903),(7,t127904)])
theorem t88438_ok : checkTreeNode 11 72 10 [1,3,9,0,0,8,6,0,5,2] [] [] t88438 = true := by
  dsimp only [t88438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127901_ok,t127902_ok,t127903_ok,t127904_ok]
  decide +kernel
def t88437 : CertTree := (.branch false t127896 [(2,t127897),(3,t127898),(4,t127899),(7,t127900)])
theorem t88437_ok : checkTreeNode 11 72 10 [1,3,0,0,0,8,6,0,5,2] [9] [] t88437 = true := by
  dsimp only [t88437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127896_ok,t127897_ok,t127898_ok,t127899_ok,t127900_ok]
  decide +kernel
def t88436 : CertTree := (.branch false t127892 [(2,t127893),(3,t127894),(5,t127895)])
theorem t88436_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,6,9,5,2] [] [] t88436 = true := by
  dsimp only [t88436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127892_ok,t127893_ok,t127894_ok,t127895_ok]
  decide +kernel
def t88435 : CertTree := (.branch false t127888 [(2,t127889),(3,t127890),(7,t127891)])
theorem t88435_ok : checkTreeNode 11 72 10 [1,3,0,0,8,9,6,0,5,2] [] [] t88435 = true := by
  dsimp only [t88435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127888_ok,t127889_ok,t127890_ok,t127891_ok]
  decide +kernel
def t88434 : CertTree := (.branch false t127884 [(2,t127885),(5,t127886),(7,t127887)])
theorem t88434_ok : checkTreeNode 11 72 10 [1,3,0,9,8,0,6,0,5,2] [] [] t88434 = true := by
  dsimp only [t88434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127884_ok,t127885_ok,t127886_ok,t127887_ok]
  decide +kernel
def t88433 : CertTree := (.branch false t127880 [(3,t127881),(5,t127882),(7,t127883)])
theorem t88433_ok : checkTreeNode 11 72 10 [1,3,9,0,8,0,6,0,5,2] [] [] t88433 = true := by
  dsimp only [t88433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127880_ok,t127881_ok,t127882_ok,t127883_ok]
  decide +kernel
def t88432 : CertTree := (.branch false t127875 [(2,t127876),(3,t127877),(5,t127878),(7,t127879)])
theorem t88432_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,6,0,5,2] [9] [] t88432 = true := by
  dsimp only [t88432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127875_ok,t127876_ok,t127877_ok,t127878_ok,t127879_ok]
  decide +kernel
def t88431 : CertTree := (.branch false t127871 [(2,t127872),(4,t127873),(5,t127874)])
theorem t88431_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,6,9,5,2] [] [] t88431 = true := by
  dsimp only [t88431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127871_ok,t127872_ok,t127873_ok,t127874_ok]
  decide +kernel
def t88430 : CertTree := (.branch false t127867 [(2,t127868),(4,t127869),(7,t127870)])
theorem t88430_ok : checkTreeNode 11 72 10 [1,3,0,8,0,9,6,0,5,2] [] [] t88430 = true := by
  dsimp only [t88430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127867_ok,t127868_ok,t127869_ok,t127870_ok]
  decide +kernel
def t88429 : CertTree := (.branch false t127863 [(2,t127864),(5,t127865),(7,t127866)])
theorem t88429_ok : checkTreeNode 11 72 10 [1,3,0,8,9,0,6,0,5,2] [] [] t88429 = true := by
  dsimp only [t88429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127863_ok,t127864_ok,t127865_ok,t127866_ok]
  decide +kernel
def t88428 : CertTree := (.branch false t127859 [(4,t127860),(5,t127861),(7,t127862)])
theorem t88428_ok : checkTreeNode 11 72 10 [1,3,9,8,0,0,6,0,5,2] [] [] t88428 = true := by
  dsimp only [t88428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127859_ok,t127860_ok,t127861_ok,t127862_ok]
  decide +kernel
def t88427 : CertTree := (.branch false t127854 [(2,t127855),(4,t127856),(5,t127857),(7,t127858)])
theorem t88427_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,6,0,5,2] [9] [] t88427 = true := by
  dsimp only [t88427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127854_ok,t127855_ok,t127856_ok,t127857_ok,t127858_ok]
  decide +kernel
def t88426 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t88426_ok : checkTreeNode 11 72 10 [1,3,8,0,0,0,6,9,5,2] [] [] t88426 = true := by
  decide +kernel
def t88425 : CertTree := (.branch false t127850 [(3,t127851),(4,t127852),(7,t127853)])
theorem t88425_ok : checkTreeNode 11 72 10 [1,3,8,0,0,9,6,0,5,2] [] [] t88425 = true := by
  dsimp only [t88425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127850_ok,t127851_ok,t127852_ok,t127853_ok]
  decide +kernel
def t88424 : CertTree := (.branch false t127846 [(3,t127847),(5,t127848),(7,t127849)])
theorem t88424_ok : checkTreeNode 11 72 10 [1,3,8,0,9,0,6,0,5,2] [] [] t88424 = true := by
  dsimp only [t88424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127846_ok,t127847_ok,t127848_ok,t127849_ok]
  decide +kernel
def t88423 : CertTree := (.branch false t127842 [(4,t127843),(5,t127844),(7,t127845)])
theorem t88423_ok : checkTreeNode 11 72 10 [1,3,8,9,0,0,6,0,5,2] [] [] t88423 = true := by
  dsimp only [t88423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127842_ok,t127843_ok,t127844_ok,t127845_ok]
  decide +kernel
def t88422 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t88422_ok : checkTreeNode 11 72 10 [1,3,8,0,0,0,6,0,5,2] [9] [] t88422 = true := by
  decide +kernel
def t53008 : CertTree := (.branch false t88442 [(2,t88443),(3,t88444),(4,t88445),(5,t88446)])
theorem t53008_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,6,8,5,2] [] [] t53008 = true := by
  dsimp only [t53008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88442_ok,t88443_ok,t88444_ok,t88445_ok,t88446_ok]
  decide +kernel
def t53007 : CertTree := (.branch false t88437 [(2,t88438),(3,t88439),(4,t88440),(7,t88441)])
theorem t53007_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,6,0,5,2] [] [] t53007 = true := by
  dsimp only [t53007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88437_ok,t88438_ok,t88439_ok,t88440_ok,t88441_ok]
  decide +kernel
def t53006 : CertTree := (.branch false t88432 [(2,t88433),(3,t88434),(5,t88435),(7,t88436)])
theorem t53006_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,6,0,5,2] [] [] t53006 = true := by
  dsimp only [t53006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88432_ok,t88433_ok,t88434_ok,t88435_ok,t88436_ok]
  decide +kernel
def t53005 : CertTree := (.branch false t88427 [(2,t88428),(4,t88429),(5,t88430),(7,t88431)])
theorem t53005_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,6,0,5,2] [] [] t53005 = true := by
  dsimp only [t53005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88427_ok,t88428_ok,t88429_ok,t88430_ok,t88431_ok]
  decide +kernel
def t53004 : CertTree := (.branch false t88422 [(3,t88423),(4,t88424),(5,t88425),(7,t88426)])
theorem t53004_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,6,0,5,2] [] [] t53004 = true := by
  dsimp only [t53004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88422_ok,t88423_ok,t88424_ok,t88425_ok,t88426_ok]
  decide +kernel
def t53003 : CertTree := (.dual 1 [(1,p 0x21081a59218c6)] [])
theorem t53003_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,6,0,5,2] [8] [] t53003 = true := by
  decide +kernel
def t27064 : CertTree := (.branch false t53003 [(2,t53004),(3,t53005),(4,t53006),(5,t53007),(7,t53008)])
theorem t27064_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,6,0,5,2] [] [] t27064 = true := by
  dsimp only [t27064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53003_ok,t53004_ok,t53005_ok,t53006_ok,t53007_ok,t53008_ok]
  decide +kernel
def t11106 : CertTree := (.advance 8 10 t27064)
theorem t11106_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,6,0,5,2] [] [] t11106 = true := by
  dsimp only [t11106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27064_ok]
  decide +kernel
end Pure11L72
