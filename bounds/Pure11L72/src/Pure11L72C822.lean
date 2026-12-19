import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229445 : CertTree := (.conflictDup 3 6 7 10)
theorem t229445_ok : checkTreeNode 11 72 17 [2,1,11,8,10,7,6,16,5,4] [15] [] t229445 = true := by
  decide +kernel
def t229444 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229444_ok : checkTreeNode 11 72 17 [2,1,11,8,10,7,6,0,5,4] [16,15] [] t229444 = true := by
  decide +kernel
def t229443 : CertTree := (.conflictDup 0 4 7 10)
theorem t229443_ok : checkTreeNode 11 72 17 [2,1,10,12,7,8,6,16,5,4] [] [] t229443 = true := by
  decide +kernel
def t229442 : CertTree := (.dual 1 [] [])
theorem t229442_ok : checkTreeNode 11 72 17 [2,1,10,12,7,8,6,0,5,4] [16] [] t229442 = true := by
  decide +kernel
def t227562 : CertTree := (.conflictDup 1 4 7 9)
theorem t227562_ok : checkTreeNode 11 72 16 [2,1,11,8,10,7,6,15,5,4] [] [] t227562 = true := by
  decide +kernel
def t227561 : CertTree := (.branch false t229444 [(7,t229445)])
theorem t227561_ok : checkTreeNode 11 72 16 [2,1,11,8,10,7,6,0,5,4] [15] [] t227561 = true := by
  dsimp only [t227561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229444_ok,t229445_ok]
  decide +kernel
def t227560 : CertTree := (.branch false t229442 [(7,t229443)])
theorem t227560_ok : checkTreeNode 11 72 16 [2,1,10,12,7,8,6,0,5,4] [] [] t227560 = true := by
  dsimp only [t227560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229442_ok,t229443_ok]
  decide +kernel
def t224019 : CertTree := (.conflictDup 0 4 7 10)
theorem t224019_ok : checkTreeNode 11 72 15 [3,1,14,2,9,6,10,8,5,7] [] [] t224019 = true := by
  decide +kernel
def t224018 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224018_ok : checkTreeNode 11 72 15 [3,1,0,2,9,6,10,8,5,7] [14] [] t224018 = true := by
  decide +kernel
def t224015 : CertTree := (.branch false t227561 [(7,t227562)])
theorem t224015_ok : checkTreeNode 11 72 15 [2,1,11,8,10,7,6,0,5,4] [] [] t224015 = true := by
  dsimp only [t224015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227561_ok,t227562_ok]
  decide +kernel
def t224014 : CertTree := (.advance 4 6 t227560)
theorem t224014_ok : checkTreeNode 11 72 15 [2,1,10,12,7,8,6,0,5,4] [] [] t224014 = true := by
  dsimp only [t224014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227560_ok]
  decide +kernel
def t215664 : CertTree := (.branch false t224018 [(2,t224019)])
theorem t215664_ok : checkTreeNode 11 72 14 [3,1,0,2,9,6,10,8,5,7] [] [] t215664 = true := by
  dsimp only [t215664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224018_ok,t224019_ok]
  decide +kernel
def t215662 : CertTree := (.conflictDup 2 4 6 9)
theorem t215662_ok : checkTreeNode 11 72 14 [2,1,13,8,12,7,10,6,5,4] [] [] t215662 = true := by
  decide +kernel
def t215661 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t215661_ok : checkTreeNode 11 72 14 [2,1,0,8,12,7,10,6,5,4] [13] [] t215661 = true := by
  decide +kernel
def t215660 : CertTree := (.conflictDup 0 4 6 10)
theorem t215660_ok : checkTreeNode 11 72 14 [2,1,13,7,10,12,8,6,5,4] [] [] t215660 = true := by
  decide +kernel
def t215659 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t215659_ok : checkTreeNode 11 72 14 [2,1,0,7,10,12,8,6,5,4] [13] [] t215659 = true := by
  decide +kernel
def t215658 : CertTree := (.conflictDup 1 4 6 9)
theorem t215658_ok : checkTreeNode 11 72 14 [2,1,13,7,12,8,10,6,5,4] [] [] t215658 = true := by
  decide +kernel
def t215657 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t215657_ok : checkTreeNode 11 72 14 [2,1,0,7,12,8,10,6,5,4] [13] [] t215657 = true := by
  decide +kernel
def t215656 : CertTree := (.advance 0 3 t224015)
theorem t215656_ok : checkTreeNode 11 72 14 [2,1,11,8,10,7,6,0,5,4] [] [] t215656 = true := by
  dsimp only [t215656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224015_ok]
  decide +kernel
def t215655 : CertTree := (.advance 5 7 t224014)
theorem t215655_ok : checkTreeNode 11 72 14 [2,1,10,12,7,8,6,0,5,4] [] [] t215655 = true := by
  dsimp only [t215655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224014_ok]
  decide +kernel
def t215654 : CertTree := (.conflictDup 0 4 7 10)
theorem t215654_ok : checkTreeNode 11 72 14 [2,1,11,8,7,10,6,13,5,4] [] [] t215654 = true := by
  decide +kernel
def t215653 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t215653_ok : checkTreeNode 11 72 14 [2,1,11,8,7,10,6,0,5,4] [13] [] t215653 = true := by
  decide +kernel
def t198821 : CertTree := (.advance 7 9 t215664)
theorem t198821_ok : checkTreeNode 11 72 13 [3,1,0,2,9,6,10,8,5,7] [] [] t198821 = true := by
  dsimp only [t198821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215664_ok]
  decide +kernel
def t198809 : CertTree := (.conflictDup 4 6 6 10)
theorem t198809_ok : checkTreeNode 11 72 13 [2,1,0,8,12,10,7,6,5,4] [] [] t198809 = true := by
  decide +kernel
def t198808 : CertTree := (.conflictDup 0 3 7 10)
theorem t198808_ok : checkTreeNode 11 72 13 [2,1,12,8,0,10,7,6,5,4] [] [] t198808 = true := by
  decide +kernel
def t198807 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198807_ok : checkTreeNode 11 72 13 [2,1,0,8,0,10,7,6,5,4] [12] [] t198807 = true := by
  decide +kernel
def t198806 : CertTree := (.branch false t215661 [(2,t215662)])
theorem t198806_ok : checkTreeNode 11 72 13 [2,1,0,8,12,7,10,6,5,4] [] [] t198806 = true := by
  dsimp only [t198806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215661_ok,t215662_ok]
  decide +kernel
def t198805 : CertTree := (.conflictDup 0 3 7 10)
theorem t198805_ok : checkTreeNode 11 72 13 [2,1,12,8,0,7,10,6,5,4] [] [] t198805 = true := by
  decide +kernel
def t198804 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t198804_ok : checkTreeNode 11 72 13 [2,1,0,8,0,7,10,6,5,4] [12] [] t198804 = true := by
  decide +kernel
def t198803 : CertTree := (.conflictDup 3 5 6 8)
theorem t198803_ok : checkTreeNode 11 72 13 [2,1,0,8,10,7,12,6,5,4] [] [] t198803 = true := by
  decide +kernel
def t198802 : CertTree := (.conflictDup 0 3 7 10)
theorem t198802_ok : checkTreeNode 11 72 13 [2,1,12,8,10,7,0,6,5,4] [] [] t198802 = true := by
  decide +kernel
def t198801 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t198801_ok : checkTreeNode 11 72 13 [2,1,0,8,10,7,0,6,5,4] [12] [] t198801 = true := by
  decide +kernel
def t198800 : CertTree := (.conflictDup 3 5 6 9)
theorem t198800_ok : checkTreeNode 11 72 13 [2,1,0,12,7,10,8,6,5,4] [] [] t198800 = true := by
  decide +kernel
def t198799 : CertTree := (.conflictDup 0 3 7 10)
theorem t198799_ok : checkTreeNode 11 72 13 [2,1,12,0,7,10,8,6,5,4] [] [] t198799 = true := by
  decide +kernel
def t198798 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t198798_ok : checkTreeNode 11 72 13 [2,1,0,0,7,10,8,6,5,4] [12] [] t198798 = true := by
  decide +kernel
def t198797 : CertTree := (.conflictDup 4 6 6 9)
theorem t198797_ok : checkTreeNode 11 72 13 [2,1,0,10,7,12,8,6,5,4] [] [] t198797 = true := by
  decide +kernel
def t198796 : CertTree := (.conflictDup 0 3 7 10)
theorem t198796_ok : checkTreeNode 11 72 13 [2,1,12,10,7,0,8,6,5,4] [] [] t198796 = true := by
  decide +kernel
def t198795 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t198795_ok : checkTreeNode 11 72 13 [2,1,0,10,7,0,8,6,5,4] [12] [] t198795 = true := by
  decide +kernel
def t198794 : CertTree := (.conflictDup 3 5 6 9)
theorem t198794_ok : checkTreeNode 11 72 13 [2,1,0,7,12,10,8,6,5,4] [] [] t198794 = true := by
  decide +kernel
def t198793 : CertTree := (.conflictDup 0 3 7 10)
theorem t198793_ok : checkTreeNode 11 72 13 [2,1,12,7,0,10,8,6,5,4] [] [] t198793 = true := by
  decide +kernel
def t198792 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198792_ok : checkTreeNode 11 72 13 [2,1,0,7,0,10,8,6,5,4] [12] [] t198792 = true := by
  decide +kernel
def t198791 : CertTree := (.branch false t215659 [(2,t215660)])
theorem t198791_ok : checkTreeNode 11 72 13 [2,1,0,7,10,12,8,6,5,4] [] [] t198791 = true := by
  dsimp only [t198791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215659_ok,t215660_ok]
  decide +kernel
def t198790 : CertTree := (.conflictDup 0 3 7 10)
theorem t198790_ok : checkTreeNode 11 72 13 [2,1,12,7,10,0,8,6,5,4] [] [] t198790 = true := by
  decide +kernel
def t198789 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t198789_ok : checkTreeNode 11 72 13 [2,1,0,7,10,0,8,6,5,4] [12] [] t198789 = true := by
  decide +kernel
def t198788 : CertTree := (.branch false t215657 [(2,t215658)])
theorem t198788_ok : checkTreeNode 11 72 13 [2,1,0,7,12,8,10,6,5,4] [] [] t198788 = true := by
  dsimp only [t198788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215657_ok,t215658_ok]
  decide +kernel
def t198787 : CertTree := (.conflictDup 0 3 7 10)
theorem t198787_ok : checkTreeNode 11 72 13 [2,1,12,7,0,8,10,6,5,4] [] [] t198787 = true := by
  decide +kernel
def t198786 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t198786_ok : checkTreeNode 11 72 13 [2,1,0,7,0,8,10,6,5,4] [12] [] t198786 = true := by
  decide +kernel
def t198785 : CertTree := (.conflictDup 4 6 6 8)
theorem t198785_ok : checkTreeNode 11 72 13 [2,1,0,7,10,8,12,6,5,4] [] [] t198785 = true := by
  decide +kernel
def t198784 : CertTree := (.conflictDup 0 3 7 10)
theorem t198784_ok : checkTreeNode 11 72 13 [2,1,12,7,10,8,0,6,5,4] [] [] t198784 = true := by
  decide +kernel
def t198783 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t198783_ok : checkTreeNode 11 72 13 [2,1,0,7,10,8,0,6,5,4] [12] [] t198783 = true := by
  decide +kernel
def t198782 : CertTree := (.conflictDup 2 4 6 9)
theorem t198782_ok : checkTreeNode 11 72 13 [2,1,12,10,8,7,6,11,5,4] [] [] t198782 = true := by
  decide +kernel
def t198781 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t198781_ok : checkTreeNode 11 72 13 [2,1,0,10,8,7,6,11,5,4] [12] [] t198781 = true := by
  decide +kernel
def t198780 : CertTree := (.conflictDup 4 7 7 10)
theorem t198780_ok : checkTreeNode 11 72 13 [2,1,0,10,8,7,6,12,5,4] [11] [] t198780 = true := by
  decide +kernel
def t198779 : CertTree := (.conflictDup 1 3 5 7)
theorem t198779_ok : checkTreeNode 11 72 13 [2,1,12,10,8,7,6,0,5,4] [11] [] t198779 = true := by
  decide +kernel
def t198778 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198778_ok : checkTreeNode 11 72 13 [2,1,0,10,8,7,6,0,5,4] [12,11] [] t198778 = true := by
  decide +kernel
def t198777 : CertTree := (.advance 5 7 t215656)
theorem t198777_ok : checkTreeNode 11 72 13 [2,1,11,8,10,7,6,0,5,4] [] [] t198777 = true := by
  dsimp only [t198777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215656_ok]
  decide +kernel
def t198776 : CertTree := (.conflictDup 4 6 7 9)
theorem t198776_ok : checkTreeNode 11 72 13 [2,1,0,8,10,7,6,12,5,4] [11] [] t198776 = true := by
  decide +kernel
def t198775 : CertTree := (.conflictDup 1 3 5 7)
theorem t198775_ok : checkTreeNode 11 72 13 [2,1,12,8,10,7,6,0,5,4] [11] [] t198775 = true := by
  decide +kernel
def t198774 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198774_ok : checkTreeNode 11 72 13 [2,1,0,8,10,7,6,0,5,4] [12,11] [] t198774 = true := by
  decide +kernel
def t198773 : CertTree := (.conflictDup 4 7 7 10)
theorem t198773_ok : checkTreeNode 11 72 13 [2,1,0,10,7,8,6,12,5,4] [11] [] t198773 = true := by
  decide +kernel
def t198772 : CertTree := (.conflictDup 0 3 4 6)
theorem t198772_ok : checkTreeNode 11 72 13 [2,1,12,10,7,8,6,0,5,4] [11] [] t198772 = true := by
  decide +kernel
def t198771 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198771_ok : checkTreeNode 11 72 13 [2,1,0,10,7,8,6,0,5,4] [12,11] [] t198771 = true := by
  decide +kernel
def t198770 : CertTree := (.conflictDup 4 7 7 10)
theorem t198770_ok : checkTreeNode 11 72 13 [2,1,10,0,7,8,6,12,5,4] [] [] t198770 = true := by
  decide +kernel
def t198769 : CertTree := (.advance 0 3 t215655)
theorem t198769_ok : checkTreeNode 11 72 13 [2,1,10,12,7,8,6,0,5,4] [] [] t198769 = true := by
  dsimp only [t198769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215655_ok]
  decide +kernel
def t198768 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t198768_ok : checkTreeNode 11 72 13 [2,1,10,0,7,8,6,0,5,4] [12] [] t198768 = true := by
  decide +kernel
def t198767 : CertTree := (.branch false t215653 [(7,t215654)])
theorem t198767_ok : checkTreeNode 11 72 13 [2,1,11,8,7,10,6,0,5,4] [] [] t198767 = true := by
  dsimp only [t198767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215653_ok,t215654_ok]
  decide +kernel
def t198766 : CertTree := (.conflictDup 4 6 7 9)
theorem t198766_ok : checkTreeNode 11 72 13 [2,1,0,8,7,10,6,12,5,4] [11] [] t198766 = true := by
  decide +kernel
def t198765 : CertTree := (.conflictDup 0 4 4 7)
theorem t198765_ok : checkTreeNode 11 72 13 [2,1,12,8,7,10,6,0,5,4] [11] [] t198765 = true := by
  decide +kernel
def t198764 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198764_ok : checkTreeNode 11 72 13 [2,1,0,8,7,10,6,0,5,4] [12,11] [] t198764 = true := by
  decide +kernel
def t198763 : CertTree := (.conflictDup 0 4 7 10)
theorem t198763_ok : checkTreeNode 11 72 13 [2,1,10,8,7,0,6,12,5,4] [] [] t198763 = true := by
  decide +kernel
def t198762 : CertTree := (.conflictDup 2 4 5 7)
theorem t198762_ok : checkTreeNode 11 72 13 [2,1,10,8,7,12,6,0,5,4] [] [] t198762 = true := by
  decide +kernel
def t198761 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198761_ok : checkTreeNode 11 72 13 [2,1,10,8,7,0,6,0,5,4] [12] [] t198761 = true := by
  decide +kernel
def t198760 : CertTree := (.conflictDup 5 7 7 9)
theorem t198760_ok : checkTreeNode 11 72 13 [2,1,0,8,7,11,6,12,5,4] [10] [] t198760 = true := by
  decide +kernel
def t198759 : CertTree := (.conflictDup 0 3 3 5)
theorem t198759_ok : checkTreeNode 11 72 13 [2,1,12,8,7,11,6,0,5,4] [10] [] t198759 = true := by
  decide +kernel
def t198758 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198758_ok : checkTreeNode 11 72 13 [2,1,0,8,7,11,6,0,5,4] [12,10] [] t198758 = true := by
  decide +kernel
def t198757 : CertTree := (.conflictDup 1 3 7 9)
theorem t198757_ok : checkTreeNode 11 72 13 [2,1,12,7,11,10,6,8,5,4] [] [] t198757 = true := by
  decide +kernel
def t198756 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t198756_ok : checkTreeNode 11 72 13 [2,1,0,7,11,10,6,8,5,4] [12] [] t198756 = true := by
  decide +kernel
def t198755 : CertTree := (.conflictDup 3 5 7 9)
theorem t198755_ok : checkTreeNode 11 72 13 [2,1,0,7,10,8,6,12,5,4] [11] [] t198755 = true := by
  decide +kernel
def t198754 : CertTree := (.dual 11 [(1,p 0x54a41c4a0c),(3,p 0x4210)] [])
theorem t198754_ok : checkTreeNode 11 72 13 [2,1,12,7,10,8,6,0,5,4] [11] [] t198754 = true := by
  decide +kernel
def t198753 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198753_ok : checkTreeNode 11 72 13 [2,1,0,7,10,8,6,0,5,4] [12,11] [] t198753 = true := by
  decide +kernel
def t198752 : CertTree := (.conflictDup 2 4 7 9)
theorem t198752_ok : checkTreeNode 11 72 13 [2,1,10,7,0,8,6,12,5,4] [] [] t198752 = true := by
  decide +kernel
def t198751 : CertTree := (.conflictDup 0 4 4 6)
theorem t198751_ok : checkTreeNode 11 72 13 [2,1,10,7,12,8,6,0,5,4] [] [] t198751 = true := by
  decide +kernel
def t198750 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t198750_ok : checkTreeNode 11 72 13 [2,1,10,7,0,8,6,0,5,4] [12] [] t198750 = true := by
  decide +kernel
def t198749 : CertTree := (.conflictDup 4 6 6 8)
theorem t198749_ok : checkTreeNode 11 72 13 [2,1,0,7,8,10,6,12,5,4] [11] [] t198749 = true := by
  decide +kernel
def t198748 : CertTree := (.conflictDup 0 3 3 5)
theorem t198748_ok : checkTreeNode 11 72 13 [2,1,12,7,8,10,6,0,5,4] [11] [] t198748 = true := by
  decide +kernel
def t198747 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198747_ok : checkTreeNode 11 72 13 [2,1,0,7,8,10,6,0,5,4] [12,11] [] t198747 = true := by
  decide +kernel
def t198746 : CertTree := (.conflictDup 2 4 7 9)
theorem t198746_ok : checkTreeNode 11 72 13 [2,1,10,7,8,0,6,12,5,4] [] [] t198746 = true := by
  decide +kernel
def t198745 : CertTree := (.conflictDup 1 4 5 7)
theorem t198745_ok : checkTreeNode 11 72 13 [2,1,10,7,8,12,6,0,5,4] [] [] t198745 = true := by
  decide +kernel
def t198744 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198744_ok : checkTreeNode 11 72 13 [2,1,10,7,8,0,6,0,5,4] [12] [] t198744 = true := by
  decide +kernel
def t171342 : CertTree := (.advance 8 10 t198821)
theorem t171342_ok : checkTreeNode 11 72 12 [3,1,0,2,9,6,10,8,5,7] [] [] t171342 = true := by
  dsimp only [t171342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198821_ok]
  decide +kernel
def t171341 : CertTree := (.conflictDup 4 7 7 10)
theorem t171341_ok : checkTreeNode 11 72 12 [3,1,0,2,8,6,9,11,5,7] [] [] t171341 = true := by
  decide +kernel
def t171340 : CertTree := (.conflictDup 1 3 8 10)
theorem t171340_ok : checkTreeNode 11 72 12 [3,1,11,2,8,6,9,0,5,7] [] [] t171340 = true := by
  decide +kernel
def t171339 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171339_ok : checkTreeNode 11 72 12 [3,1,0,2,8,6,9,0,5,7] [11] [] t171339 = true := by
  decide +kernel
def t171338 : CertTree := (.conflictDup 5 7 7 10)
theorem t171338_ok : checkTreeNode 11 72 12 [3,1,0,2,6,11,10,9,5,7] [] [] t171338 = true := by
  decide +kernel
def t171337 : CertTree := (.conflictDup 1 3 8 10)
theorem t171337_ok : checkTreeNode 11 72 12 [3,1,11,2,6,0,10,9,5,7] [] [] t171337 = true := by
  decide +kernel
def t171336 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171336_ok : checkTreeNode 11 72 12 [3,1,0,2,6,0,10,9,5,7] [11] [] t171336 = true := by
  decide +kernel
def t171335 : CertTree := (.conflictDup 5 7 7 10)
theorem t171335_ok : checkTreeNode 11 72 12 [3,1,0,2,6,10,11,9,5,7] [] [] t171335 = true := by
  decide +kernel
def t171334 : CertTree := (.conflictDup 1 3 8 10)
theorem t171334_ok : checkTreeNode 11 72 12 [3,1,11,2,6,10,0,9,5,7] [] [] t171334 = true := by
  decide +kernel
def t171333 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171333_ok : checkTreeNode 11 72 12 [3,1,0,2,6,10,0,9,5,7] [11] [] t171333 = true := by
  decide +kernel
def t171311 : CertTree := (.branch false t198807 [(2,t198808),(4,t198809)])
theorem t171311_ok : checkTreeNode 11 72 12 [2,1,0,8,0,10,7,6,5,4] [] [] t171311 = true := by
  dsimp only [t171311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198807_ok,t198808_ok,t198809_ok]
  decide +kernel
def t171310 : CertTree := (.branch false t198804 [(2,t198805),(4,t198806)])
theorem t171310_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,10,6,5,4] [] [] t171310 = true := by
  dsimp only [t171310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198804_ok,t198805_ok,t198806_ok]
  decide +kernel
def t171309 : CertTree := (.branch false t198801 [(2,t198802),(6,t198803)])
theorem t171309_ok : checkTreeNode 11 72 12 [2,1,0,8,10,7,0,6,5,4] [] [] t171309 = true := by
  dsimp only [t171309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198801_ok,t198802_ok,t198803_ok]
  decide +kernel
def t171308 : CertTree := (.branch false t198798 [(2,t198799),(3,t198800)])
theorem t171308_ok : checkTreeNode 11 72 12 [2,1,0,0,7,10,8,6,5,4] [] [] t171308 = true := by
  dsimp only [t171308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198798_ok,t198799_ok,t198800_ok]
  decide +kernel
def t171307 : CertTree := (.branch false t198795 [(2,t198796),(5,t198797)])
theorem t171307_ok : checkTreeNode 11 72 12 [2,1,0,10,7,0,8,6,5,4] [] [] t171307 = true := by
  dsimp only [t171307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198795_ok,t198796_ok,t198797_ok]
  decide +kernel
def t171306 : CertTree := (.branch false t198792 [(2,t198793),(4,t198794)])
theorem t171306_ok : checkTreeNode 11 72 12 [2,1,0,7,0,10,8,6,5,4] [] [] t171306 = true := by
  dsimp only [t171306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198792_ok,t198793_ok,t198794_ok]
  decide +kernel
def t171305 : CertTree := (.branch false t198789 [(2,t198790),(5,t198791)])
theorem t171305_ok : checkTreeNode 11 72 12 [2,1,0,7,10,0,8,6,5,4] [] [] t171305 = true := by
  dsimp only [t171305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198789_ok,t198790_ok,t198791_ok]
  decide +kernel
def t171304 : CertTree := (.branch false t198786 [(2,t198787),(4,t198788)])
theorem t171304_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,10,6,5,4] [] [] t171304 = true := by
  dsimp only [t171304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198786_ok,t198787_ok,t198788_ok]
  decide +kernel
def t171303 : CertTree := (.branch false t198783 [(2,t198784),(6,t198785)])
theorem t171303_ok : checkTreeNode 11 72 12 [2,1,0,7,10,8,0,6,5,4] [] [] t171303 = true := by
  dsimp only [t171303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198783_ok,t198784_ok,t198785_ok]
  decide +kernel
def t171302 : CertTree := (.conflictDup 3 5 5 8)
theorem t171302_ok : checkTreeNode 11 72 12 [2,1,0,10,11,8,6,7,5,4] [] [] t171302 = true := by
  decide +kernel
def t171301 : CertTree := (.conflictDup 1 3 7 9)
theorem t171301_ok : checkTreeNode 11 72 12 [2,1,11,10,0,8,6,7,5,4] [] [] t171301 = true := by
  decide +kernel
def t171300 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171300_ok : checkTreeNode 11 72 12 [2,1,0,10,0,8,6,7,5,4] [11] [] t171300 = true := by
  decide +kernel
def t171299 : CertTree := (.branch false t198781 [(2,t198782)])
theorem t171299_ok : checkTreeNode 11 72 12 [2,1,0,10,8,7,6,11,5,4] [] [] t171299 = true := by
  dsimp only [t171299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198781_ok,t198782_ok]
  decide +kernel
def t171298 : CertTree := (.conflictDup 2 4 4 7)
theorem t171298_ok : checkTreeNode 11 72 12 [2,1,11,10,8,7,6,0,5,4] [] [] t171298 = true := by
  decide +kernel
def t171297 : CertTree := (.branch false t198778 [(2,t198779),(7,t198780)])
theorem t171297_ok : checkTreeNode 11 72 12 [2,1,0,10,8,7,6,0,5,4] [11] [] t171297 = true := by
  dsimp only [t171297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198778_ok,t198779_ok,t198780_ok]
  decide +kernel
def t171296 : CertTree := (.conflictDup 3 5 7 10)
theorem t171296_ok : checkTreeNode 11 72 12 [2,1,0,8,11,7,6,10,5,4] [] [] t171296 = true := by
  decide +kernel
def t171295 : CertTree := (.conflictDup 2 4 7 10)
theorem t171295_ok : checkTreeNode 11 72 12 [2,1,11,8,0,7,6,10,5,4] [] [] t171295 = true := by
  decide +kernel
def t171294 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t171294_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,6,10,5,4] [11] [] t171294 = true := by
  decide +kernel
def t171293 : CertTree := (.conflictDup 4 6 6 8)
theorem t171293_ok : checkTreeNode 11 72 12 [2,1,0,8,10,7,6,11,5,4] [] [] t171293 = true := by
  decide +kernel
def t171292 : CertTree := (.advance 1 3 t198777)
theorem t171292_ok : checkTreeNode 11 72 12 [2,1,11,8,10,7,6,0,5,4] [] [] t171292 = true := by
  dsimp only [t171292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198777_ok]
  decide +kernel
def t171291 : CertTree := (.branch false t198774 [(2,t198775),(7,t198776)])
theorem t171291_ok : checkTreeNode 11 72 12 [2,1,0,8,10,7,6,0,5,4] [11] [] t171291 = true := by
  dsimp only [t171291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198774_ok,t198775_ok,t198776_ok]
  decide +kernel
def t171290 : CertTree := (.conflictDup 3 5 6 8)
theorem t171290_ok : checkTreeNode 11 72 12 [2,1,0,10,7,8,6,11,5,4] [] [] t171290 = true := by
  decide +kernel
def t171289 : CertTree := (.conflictDup 0 3 5 7)
theorem t171289_ok : checkTreeNode 11 72 12 [2,1,11,10,7,8,6,0,5,4] [] [] t171289 = true := by
  decide +kernel
def t171288 : CertTree := (.branch false t198771 [(2,t198772),(7,t198773)])
theorem t171288_ok : checkTreeNode 11 72 12 [2,1,0,10,7,8,6,0,5,4] [11] [] t171288 = true := by
  dsimp only [t171288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198771_ok,t198772_ok,t198773_ok]
  decide +kernel
def t171287 : CertTree := (.branch false t198768 [(3,t198769),(7,t198770)])
theorem t171287_ok : checkTreeNode 11 72 12 [2,1,10,0,7,8,6,0,5,4] [] [] t171287 = true := by
  dsimp only [t171287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198768_ok,t198769_ok,t198770_ok]
  decide +kernel
def t171286 : CertTree := (.conflictDup 5 7 7 9)
theorem t171286_ok : checkTreeNode 11 72 12 [2,1,0,8,7,10,6,11,5,4] [] [] t171286 = true := by
  decide +kernel
def t171285 : CertTree := (.advance 1 3 t198767)
theorem t171285_ok : checkTreeNode 11 72 12 [2,1,11,8,7,10,6,0,5,4] [] [] t171285 = true := by
  dsimp only [t171285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198767_ok]
  decide +kernel
def t171284 : CertTree := (.branch false t198764 [(2,t198765),(7,t198766)])
theorem t171284_ok : checkTreeNode 11 72 12 [2,1,0,8,7,10,6,0,5,4] [11] [] t171284 = true := by
  dsimp only [t171284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198764_ok,t198765_ok,t198766_ok]
  decide +kernel
def t171283 : CertTree := (.branch false t198761 [(5,t198762),(7,t198763)])
theorem t171283_ok : checkTreeNode 11 72 12 [2,1,10,8,7,0,6,0,5,4] [] [] t171283 = true := by
  dsimp only [t171283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198761_ok,t198762_ok,t198763_ok]
  decide +kernel
def t171282 : CertTree := (.dual 8 [(1,p 0x44731431882c518820c2)] [])
theorem t171282_ok : checkTreeNode 11 72 12 [2,1,0,8,7,0,6,11,5,4] [10] [] t171282 = true := by
  decide +kernel
def t171281 : CertTree := (.branch false t198758 [(2,t198759),(7,t198760)])
theorem t171281_ok : checkTreeNode 11 72 12 [2,1,0,8,7,11,6,0,5,4] [10] [] t171281 = true := by
  dsimp only [t171281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198758_ok,t198759_ok,t198760_ok]
  decide +kernel
def t171280 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t171280_ok : checkTreeNode 11 72 12 [2,1,11,8,7,0,6,0,5,4] [10] [] t171280 = true := by
  decide +kernel
def t171279 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t171279_ok : checkTreeNode 11 72 12 [2,1,0,8,7,0,6,0,5,4] [11,10] [] t171279 = true := by
  decide +kernel
def t171278 : CertTree := (.branch false t198756 [(2,t198757)])
theorem t171278_ok : checkTreeNode 11 72 12 [2,1,0,7,11,10,6,8,5,4] [] [] t171278 = true := by
  dsimp only [t171278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198756_ok,t198757_ok]
  decide +kernel
def t171277 : CertTree := (.conflictDup 1 4 6 9)
theorem t171277_ok : checkTreeNode 11 72 12 [2,1,11,7,0,10,6,8,5,4] [] [] t171277 = true := by
  decide +kernel
def t171276 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171276_ok : checkTreeNode 11 72 12 [2,1,0,7,0,10,6,8,5,4] [11] [] t171276 = true := by
  decide +kernel
def t171275 : CertTree := (.conflictDup 4 6 7 10)
theorem t171275_ok : checkTreeNode 11 72 12 [2,1,0,7,11,8,6,10,5,4] [] [] t171275 = true := by
  decide +kernel
def t171274 : CertTree := (.conflictDup 1 4 7 10)
theorem t171274_ok : checkTreeNode 11 72 12 [2,1,11,7,0,8,6,10,5,4] [] [] t171274 = true := by
  decide +kernel
def t171273 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t171273_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,6,10,5,4] [11] [] t171273 = true := by
  decide +kernel
def t171272 : CertTree := (.conflictDup 3 5 6 8)
theorem t171272_ok : checkTreeNode 11 72 12 [2,1,0,7,10,8,6,11,5,4] [] [] t171272 = true := by
  decide +kernel
def t171271 : CertTree := (.conflictDup 0 3 5 7)
theorem t171271_ok : checkTreeNode 11 72 12 [2,1,11,7,10,8,6,0,5,4] [] [] t171271 = true := by
  decide +kernel
def t171270 : CertTree := (.branch false t198753 [(2,t198754),(7,t198755)])
theorem t171270_ok : checkTreeNode 11 72 12 [2,1,0,7,10,8,6,0,5,4] [11] [] t171270 = true := by
  dsimp only [t171270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198753_ok,t198754_ok,t198755_ok]
  decide +kernel
def t171269 : CertTree := (.branch false t198750 [(4,t198751),(7,t198752)])
theorem t171269_ok : checkTreeNode 11 72 12 [2,1,10,7,0,8,6,0,5,4] [] [] t171269 = true := by
  dsimp only [t171269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198750_ok,t198751_ok,t198752_ok]
  decide +kernel
def t171268 : CertTree := (.conflictDup 5 7 7 9)
theorem t171268_ok : checkTreeNode 11 72 12 [2,1,0,7,8,10,6,11,5,4] [] [] t171268 = true := by
  decide +kernel
def t171267 : CertTree := (.conflictDup 2 4 4 6)
theorem t171267_ok : checkTreeNode 11 72 12 [2,1,11,7,8,10,6,0,5,4] [] [] t171267 = true := by
  decide +kernel
def t171266 : CertTree := (.branch false t198747 [(2,t198748),(7,t198749)])
theorem t171266_ok : checkTreeNode 11 72 12 [2,1,0,7,8,10,6,0,5,4] [11] [] t171266 = true := by
  dsimp only [t171266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198747_ok,t198748_ok,t198749_ok]
  decide +kernel
def t171265 : CertTree := (.branch false t198744 [(5,t198745),(7,t198746)])
theorem t171265_ok : checkTreeNode 11 72 12 [2,1,10,7,8,0,6,0,5,4] [] [] t171265 = true := by
  dsimp only [t171265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198744_ok,t198745_ok,t198746_ok]
  decide +kernel
def t135765 : CertTree := (.conflictDup 3 5 8 10)
theorem t135765_ok : checkTreeNode 11 72 11 [3,1,0,2,10,6,9,8,5,7] [] [] t135765 = true := by
  decide +kernel
def t135764 : CertTree := (.conflictDup 2 4 8 10)
theorem t135764_ok : checkTreeNode 11 72 11 [3,1,10,2,0,6,9,8,5,7] [] [] t135764 = true := by
  decide +kernel
def t135763 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135763_ok : checkTreeNode 11 72 11 [3,1,0,2,0,6,9,8,5,7] [10] [] t135763 = true := by
  decide +kernel
def t135762 : CertTree := (.advance 3 5 t171342)
theorem t135762_ok : checkTreeNode 11 72 11 [3,1,0,2,9,6,10,8,5,7] [] [] t135762 = true := by
  dsimp only [t135762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171342_ok]
  decide +kernel
def t135761 : CertTree := (.conflictDup 2 4 8 10)
theorem t135761_ok : checkTreeNode 11 72 11 [3,1,10,2,9,6,0,8,5,7] [] [] t135761 = true := by
  decide +kernel
def t135760 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135760_ok : checkTreeNode 11 72 11 [3,1,0,2,9,6,0,8,5,7] [10] [] t135760 = true := by
  decide +kernel
def t135759 : CertTree := (.conflictDup 4 6 7 9)
theorem t135759_ok : checkTreeNode 11 72 11 [3,1,0,2,9,6,8,10,5,7] [] [] t135759 = true := by
  decide +kernel
def t135758 : CertTree := (.conflictDup 2 4 8 10)
theorem t135758_ok : checkTreeNode 11 72 11 [3,1,10,2,9,6,8,0,5,7] [] [] t135758 = true := by
  decide +kernel
def t135757 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135757_ok : checkTreeNode 11 72 11 [3,1,0,2,9,6,8,0,5,7] [10] [] t135757 = true := by
  decide +kernel
def t135756 : CertTree := (.branch false t171339 [(2,t171340),(7,t171341)])
theorem t135756_ok : checkTreeNode 11 72 11 [3,1,0,2,8,6,9,0,5,7] [] [] t135756 = true := by
  dsimp only [t135756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171339_ok,t171340_ok,t171341_ok]
  decide +kernel
def t135755 : CertTree := (.conflictDup 3 6 6 8)
theorem t135755_ok : checkTreeNode 11 72 11 [3,1,0,2,9,6,10,7,5,8] [] [] t135755 = true := by
  decide +kernel
def t135754 : CertTree := (.conflictDup 1 4 8 10)
theorem t135754_ok : checkTreeNode 11 72 11 [3,1,10,2,9,6,0,7,5,8] [] [] t135754 = true := by
  decide +kernel
def t135753 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135753_ok : checkTreeNode 11 72 11 [3,1,0,2,9,6,0,7,5,8] [10] [] t135753 = true := by
  decide +kernel
def t135752 : CertTree := (.branch false t171336 [(2,t171337),(5,t171338)])
theorem t135752_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,10,9,5,7] [] [] t135752 = true := by
  dsimp only [t135752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171336_ok,t171337_ok,t171338_ok]
  decide +kernel
def t135751 : CertTree := (.branch false t171333 [(2,t171334),(6,t171335)])
theorem t135751_ok : checkTreeNode 11 72 11 [3,1,0,2,6,10,0,9,5,7] [] [] t135751 = true := by
  dsimp only [t135751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171333_ok,t171334_ok,t171335_ok]
  decide +kernel
def t135750 : CertTree := (.conflictDup 2 4 8 10)
theorem t135750_ok : checkTreeNode 11 72 11 [3,1,10,2,6,0,0,9,5,7] [] [] t135750 = true := by
  decide +kernel
def t135749 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135749_ok : checkTreeNode 11 72 11 [3,1,0,2,6,0,0,9,5,7] [10] [] t135749 = true := by
  decide +kernel
def t135748 : CertTree := (.conflictDup 4 6 7 9)
theorem t135748_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,0,10,5,7] [] [] t135748 = true := by
  decide +kernel
def t135747 : CertTree := (.dual 9 [(1,p 0x54941c420c2c518828c2)] [])
theorem t135747_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,10,0,5,7] [] [] t135747 = true := by
  decide +kernel
def t135746 : CertTree := (.conflictDup 2 4 8 10)
theorem t135746_ok : checkTreeNode 11 72 11 [3,1,10,2,6,9,0,0,5,7] [] [] t135746 = true := by
  decide +kernel
def t135745 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135745_ok : checkTreeNode 11 72 11 [3,1,0,2,6,9,0,0,5,7] [10] [] t135745 = true := by
  decide +kernel
def t135696 : CertTree := (.conflictDup 4 6 6 9)
theorem t135696_ok : checkTreeNode 11 72 11 [2,1,0,0,8,10,7,6,5,4] [] [] t135696 = true := by
  decide +kernel
def t135695 : CertTree := (.conflictDup 3 5 6 9)
theorem t135695_ok : checkTreeNode 11 72 11 [2,1,0,10,8,0,7,6,5,4] [] [] t135695 = true := by
  decide +kernel
def t135694 : CertTree := (.conflictDup 1 3 7 9)
theorem t135694_ok : checkTreeNode 11 72 11 [2,1,10,0,8,0,7,6,5,4] [] [] t135694 = true := by
  decide +kernel
def t135693 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135693_ok : checkTreeNode 11 72 11 [2,1,0,0,8,0,7,6,5,4] [10] [] t135693 = true := by
  decide +kernel
def t135692 : CertTree := (.advance 7 9 t171311)
theorem t135692_ok : checkTreeNode 11 72 11 [2,1,0,8,0,10,7,6,5,4] [] [] t135692 = true := by
  dsimp only [t135692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171311_ok]
  decide +kernel
def t135691 : CertTree := (.conflictDup 3 5 6 9)
theorem t135691_ok : checkTreeNode 11 72 11 [2,1,0,8,10,0,7,6,5,4] [] [] t135691 = true := by
  decide +kernel
def t135690 : CertTree := (.conflictDup 1 3 7 9)
theorem t135690_ok : checkTreeNode 11 72 11 [2,1,10,8,0,0,7,6,5,4] [] [] t135690 = true := by
  decide +kernel
def t135689 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135689_ok : checkTreeNode 11 72 11 [2,1,0,8,0,0,7,6,5,4] [10] [] t135689 = true := by
  decide +kernel
def t135688 : CertTree := (.advance 7 9 t171310)
theorem t135688_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,10,6,5,4] [] [] t135688 = true := by
  dsimp only [t135688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171310_ok]
  decide +kernel
def t135687 : CertTree := (.advance 7 9 t171309)
theorem t135687_ok : checkTreeNode 11 72 11 [2,1,0,8,10,7,0,6,5,4] [] [] t135687 = true := by
  dsimp only [t135687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171309_ok]
  decide +kernel
def t135686 : CertTree := (.conflictDup 1 3 7 9)
theorem t135686_ok : checkTreeNode 11 72 11 [2,1,10,8,0,7,0,6,5,4] [] [] t135686 = true := by
  decide +kernel
def t135685 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t135685_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,0,6,5,4] [10] [] t135685 = true := by
  decide +kernel
def t135684 : CertTree := (.advance 7 9 t171308)
theorem t135684_ok : checkTreeNode 11 72 11 [2,1,0,0,7,10,8,6,5,4] [] [] t135684 = true := by
  dsimp only [t135684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171308_ok]
  decide +kernel
def t135683 : CertTree := (.advance 7 9 t171307)
theorem t135683_ok : checkTreeNode 11 72 11 [2,1,0,10,7,0,8,6,5,4] [] [] t135683 = true := by
  dsimp only [t135683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171307_ok]
  decide +kernel
def t135682 : CertTree := (.conflictDup 1 3 7 9)
theorem t135682_ok : checkTreeNode 11 72 11 [2,1,10,0,7,0,8,6,5,4] [] [] t135682 = true := by
  decide +kernel
def t135681 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135681_ok : checkTreeNode 11 72 11 [2,1,0,0,7,0,8,6,5,4] [10] [] t135681 = true := by
  decide +kernel
def t135680 : CertTree := (.advance 7 9 t171306)
theorem t135680_ok : checkTreeNode 11 72 11 [2,1,0,7,0,10,8,6,5,4] [] [] t135680 = true := by
  dsimp only [t135680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171306_ok]
  decide +kernel
def t135679 : CertTree := (.advance 7 9 t171305)
theorem t135679_ok : checkTreeNode 11 72 11 [2,1,0,7,10,0,8,6,5,4] [] [] t135679 = true := by
  dsimp only [t135679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171305_ok]
  decide +kernel
def t135678 : CertTree := (.conflictDup 1 3 7 9)
theorem t135678_ok : checkTreeNode 11 72 11 [2,1,10,7,0,0,8,6,5,4] [] [] t135678 = true := by
  decide +kernel
def t135677 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135677_ok : checkTreeNode 11 72 11 [2,1,0,7,0,0,8,6,5,4] [10] [] t135677 = true := by
  decide +kernel
def t135676 : CertTree := (.advance 7 9 t171304)
theorem t135676_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,10,6,5,4] [] [] t135676 = true := by
  dsimp only [t135676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171304_ok]
  decide +kernel
def t135675 : CertTree := (.advance 7 9 t171303)
theorem t135675_ok : checkTreeNode 11 72 11 [2,1,0,7,10,8,0,6,5,4] [] [] t135675 = true := by
  dsimp only [t135675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171303_ok]
  decide +kernel
def t135674 : CertTree := (.conflictDup 1 3 7 9)
theorem t135674_ok : checkTreeNode 11 72 11 [2,1,10,7,0,8,0,6,5,4] [] [] t135674 = true := by
  decide +kernel
def t135673 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t135673_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,0,6,5,4] [10] [] t135673 = true := by
  decide +kernel
def t135672 : CertTree := (.conflictDup 4 6 6 9)
theorem t135672_ok : checkTreeNode 11 72 11 [2,1,0,0,10,8,6,7,5,4] [] [] t135672 = true := by
  decide +kernel
def t135671 : CertTree := (.branch false t171300 [(2,t171301),(4,t171302)])
theorem t135671_ok : checkTreeNode 11 72 11 [2,1,0,10,0,8,6,7,5,4] [] [] t135671 = true := by
  dsimp only [t135671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171300_ok,t171301_ok,t171302_ok]
  decide +kernel
def t135670 : CertTree := (.conflictDup 0 3 6 8)
theorem t135670_ok : checkTreeNode 11 72 11 [2,1,10,0,0,8,6,7,5,4] [] [] t135670 = true := by
  decide +kernel
def t135669 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t135669_ok : checkTreeNode 11 72 11 [2,1,0,0,0,8,6,7,5,4] [10] [] t135669 = true := by
  decide +kernel
def t135668 : CertTree := (.conflictDup 5 7 7 10)
theorem t135668_ok : checkTreeNode 11 72 11 [2,1,0,0,8,10,6,7,5,4] [] [] t135668 = true := by
  decide +kernel
def t135667 : CertTree := (.conflictDup 3 5 6 9)
theorem t135667_ok : checkTreeNode 11 72 11 [2,1,0,10,8,0,6,7,5,4] [] [] t135667 = true := by
  decide +kernel
def t135666 : CertTree := (.conflictDup 0 3 6 8)
theorem t135666_ok : checkTreeNode 11 72 11 [2,1,10,0,8,0,6,7,5,4] [] [] t135666 = true := by
  decide +kernel
def t135665 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135665_ok : checkTreeNode 11 72 11 [2,1,0,0,8,0,6,7,5,4] [10] [] t135665 = true := by
  decide +kernel
def t135664 : CertTree := (.conflictDup 5 7 7 10)
theorem t135664_ok : checkTreeNode 11 72 11 [2,1,0,8,0,10,6,7,5,4] [] [] t135664 = true := by
  decide +kernel
def t135663 : CertTree := (.conflictDup 3 5 6 9)
theorem t135663_ok : checkTreeNode 11 72 11 [2,1,0,8,10,0,6,7,5,4] [] [] t135663 = true := by
  decide +kernel
def t135662 : CertTree := (.conflictDup 2 4 6 9)
theorem t135662_ok : checkTreeNode 11 72 11 [2,1,10,8,0,0,6,7,5,4] [] [] t135662 = true := by
  decide +kernel
def t135661 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135661_ok : checkTreeNode 11 72 11 [2,1,0,8,0,0,6,7,5,4] [10] [] t135661 = true := by
  decide +kernel
def t135660 : CertTree := (.conflictDup 4 6 7 9)
theorem t135660_ok : checkTreeNode 11 72 11 [2,1,0,0,8,7,6,10,5,4] [] [] t135660 = true := by
  decide +kernel
def t135659 : CertTree := (.branch false t171297 [(2,t171298),(7,t171299)])
theorem t135659_ok : checkTreeNode 11 72 11 [2,1,0,10,8,7,6,0,5,4] [] [] t135659 = true := by
  dsimp only [t135659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171297_ok,t171298_ok,t171299_ok]
  decide +kernel
def t135658 : CertTree := (.conflictDup 0 3 5 7)
theorem t135658_ok : checkTreeNode 11 72 11 [2,1,10,0,8,7,6,0,5,4] [] [] t135658 = true := by
  decide +kernel
def t135657 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t135657_ok : checkTreeNode 11 72 11 [2,1,0,0,8,7,6,0,5,4] [10] [] t135657 = true := by
  decide +kernel
def t135656 : CertTree := (.branch false t171294 [(2,t171295),(4,t171296)])
theorem t135656_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,6,10,5,4] [] [] t135656 = true := by
  dsimp only [t135656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171294_ok,t171295_ok,t171296_ok]
  decide +kernel
def t135655 : CertTree := (.branch false t171291 [(2,t171292),(7,t171293)])
theorem t135655_ok : checkTreeNode 11 72 11 [2,1,0,8,10,7,6,0,5,4] [] [] t135655 = true := by
  dsimp only [t135655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171291_ok,t171292_ok,t171293_ok]
  decide +kernel
def t135654 : CertTree := (.conflictDup 0 3 5 7)
theorem t135654_ok : checkTreeNode 11 72 11 [2,1,10,8,0,7,6,0,5,4] [] [] t135654 = true := by
  decide +kernel
def t135653 : CertTree := (.dual 9999 [(1333,p 0x2a520e21061e314824418820c2),(667,p 0x8420294a1c318818c2)] [])
theorem t135653_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,6,0,5,4] [10] [] t135653 = true := by
  decide +kernel
def t135652 : CertTree := (.conflictDup 4 6 7 10)
theorem t135652_ok : checkTreeNode 11 72 11 [2,1,0,0,7,10,6,8,5,4] [] [] t135652 = true := by
  decide +kernel
def t135651 : CertTree := (.conflictDup 3 5 7 10)
theorem t135651_ok : checkTreeNode 11 72 11 [2,1,0,10,7,0,6,8,5,4] [] [] t135651 = true := by
  decide +kernel
def t135650 : CertTree := (.conflictDup 0 3 7 9)
theorem t135650_ok : checkTreeNode 11 72 11 [2,1,10,0,7,0,6,8,5,4] [] [] t135650 = true := by
  decide +kernel
def t135649 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135649_ok : checkTreeNode 11 72 11 [2,1,0,0,7,0,6,8,5,4] [10] [] t135649 = true := by
  decide +kernel
def t135648 : CertTree := (.conflictDup 4 6 7 9)
theorem t135648_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,6,10,5,4] [] [] t135648 = true := by
  decide +kernel
def t135647 : CertTree := (.branch false t171288 [(2,t171289),(7,t171290)])
theorem t135647_ok : checkTreeNode 11 72 11 [2,1,0,10,7,8,6,0,5,4] [] [] t135647 = true := by
  dsimp only [t135647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171288_ok,t171289_ok,t171290_ok]
  decide +kernel
def t135646 : CertTree := (.advance 1 3 t171287)
theorem t135646_ok : checkTreeNode 11 72 11 [2,1,10,0,7,8,6,0,5,4] [] [] t135646 = true := by
  dsimp only [t135646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171287_ok]
  decide +kernel
def t135645 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t135645_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,6,0,5,4] [10] [] t135645 = true := by
  decide +kernel
def t135644 : CertTree := (.conflictDup 3 5 7 9)
theorem t135644_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,6,10,5,4] [] [] t135644 = true := by
  decide +kernel
def t135643 : CertTree := (.branch false t171284 [(2,t171285),(7,t171286)])
theorem t135643_ok : checkTreeNode 11 72 11 [2,1,0,8,7,10,6,0,5,4] [] [] t135643 = true := by
  dsimp only [t135643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171284_ok,t171285_ok,t171286_ok]
  decide +kernel
def t135642 : CertTree := (.advance 1 3 t171283)
theorem t135642_ok : checkTreeNode 11 72 11 [2,1,10,8,7,0,6,0,5,4] [] [] t135642 = true := by
  dsimp only [t135642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171283_ok]
  decide +kernel
def t135641 : CertTree := (.branch false t171279 [(2,t171280),(5,t171281),(7,t171282)])
theorem t135641_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,6,0,5,4] [10] [] t135641 = true := by
  dsimp only [t135641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171279_ok,t171280_ok,t171281_ok,t171282_ok]
  decide +kernel
def t135640 : CertTree := (.branch false t171276 [(2,t171277),(4,t171278)])
theorem t135640_ok : checkTreeNode 11 72 11 [2,1,0,7,0,10,6,8,5,4] [] [] t135640 = true := by
  dsimp only [t135640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171276_ok,t171277_ok,t171278_ok]
  decide +kernel
def t135639 : CertTree := (.conflictDup 3 5 7 10)
theorem t135639_ok : checkTreeNode 11 72 11 [2,1,0,7,10,0,6,8,5,4] [] [] t135639 = true := by
  decide +kernel
def t135638 : CertTree := (.conflictDup 2 4 7 10)
theorem t135638_ok : checkTreeNode 11 72 11 [2,1,10,7,0,0,6,8,5,4] [] [] t135638 = true := by
  decide +kernel
def t135637 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135637_ok : checkTreeNode 11 72 11 [2,1,0,7,0,0,6,8,5,4] [10] [] t135637 = true := by
  decide +kernel
def t135636 : CertTree := (.branch false t171273 [(2,t171274),(4,t171275)])
theorem t135636_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,6,10,5,4] [] [] t135636 = true := by
  dsimp only [t135636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171273_ok,t171274_ok,t171275_ok]
  decide +kernel
def t135635 : CertTree := (.branch false t171270 [(2,t171271),(7,t171272)])
theorem t135635_ok : checkTreeNode 11 72 11 [2,1,0,7,10,8,6,0,5,4] [] [] t135635 = true := by
  dsimp only [t135635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171270_ok,t171271_ok,t171272_ok]
  decide +kernel
def t135634 : CertTree := (.advance 1 3 t171269)
theorem t135634_ok : checkTreeNode 11 72 11 [2,1,10,7,0,8,6,0,5,4] [] [] t135634 = true := by
  dsimp only [t135634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171269_ok]
  decide +kernel
def t135633 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t135633_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,6,0,5,4] [10] [] t135633 = true := by
  decide +kernel
def t135632 : CertTree := (.conflictDup 3 5 7 9)
theorem t135632_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,6,10,5,4] [] [] t135632 = true := by
  decide +kernel
def t135631 : CertTree := (.branch false t171266 [(2,t171267),(7,t171268)])
theorem t135631_ok : checkTreeNode 11 72 11 [2,1,0,7,8,10,6,0,5,4] [] [] t135631 = true := by
  dsimp only [t135631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171266_ok,t171267_ok,t171268_ok]
  decide +kernel
def t135630 : CertTree := (.advance 1 3 t171265)
theorem t135630_ok : checkTreeNode 11 72 11 [2,1,10,7,8,0,6,0,5,4] [] [] t135630 = true := by
  dsimp only [t135630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171265_ok]
  decide +kernel
def t135629 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t135629_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,6,0,5,4] [10] [] t135629 = true := by
  decide +kernel
def t96873 : CertTree := (.branch false t135763 [(2,t135764),(4,t135765)])
theorem t96873_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,9,8,5,7] [] [] t96873 = true := by
  dsimp only [t96873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135763_ok,t135764_ok,t135765_ok]
  decide +kernel
def t96872 : CertTree := (.branch false t135760 [(2,t135761),(6,t135762)])
theorem t96872_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,0,8,5,7] [] [] t96872 = true := by
  dsimp only [t96872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135760_ok,t135761_ok,t135762_ok]
  decide +kernel
def t96871 : CertTree := (.conflictDup 1 4 8 10)
theorem t96871_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,0,8,5,7] [] [] t96871 = true := by
  decide +kernel
def t96870 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96870_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,0,8,5,7] [9] [] t96870 = true := by
  decide +kernel
def t96869 : CertTree := (.conflictDup 5 7 7 9)
theorem t96869_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,8,9,5,7] [] [] t96869 = true := by
  decide +kernel
def t96868 : CertTree := (.branch false t135757 [(2,t135758),(7,t135759)])
theorem t96868_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,8,0,5,7] [] [] t96868 = true := by
  dsimp only [t96868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135757_ok,t135758_ok,t135759_ok]
  decide +kernel
def t96867 : CertTree := (.conflictDup 1 4 8 10)
theorem t96867_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,8,0,5,7] [] [] t96867 = true := by
  decide +kernel
def t96866 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t96866_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,8,0,5,7] [9] [] t96866 = true := by
  decide +kernel
def t96865 : CertTree := (.conflictDup 4 6 7 9)
theorem t96865_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,0,9,5,7] [] [] t96865 = true := by
  decide +kernel
def t96864 : CertTree := (.advance 3 5 t135756)
theorem t96864_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,9,0,5,7] [] [] t96864 = true := by
  dsimp only [t96864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135756_ok]
  decide +kernel
def t96863 : CertTree := (.conflictDup 1 4 8 10)
theorem t96863_ok : checkTreeNode 11 72 10 [3,1,9,2,8,6,0,0,5,7] [] [] t96863 = true := by
  decide +kernel
def t96862 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t96862_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,0,0,5,7] [9] [] t96862 = true := by
  decide +kernel
def t96861 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t96861_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,9,7,5,8] [] [] t96861 = true := by
  decide +kernel
def t96860 : CertTree := (.branch false t135753 [(2,t135754),(6,t135755)])
theorem t96860_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,0,7,5,8] [] [] t96860 = true := by
  dsimp only [t96860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135753_ok,t135754_ok,t135755_ok]
  decide +kernel
def t96859 : CertTree := (.conflictDup 0 3 8 10)
theorem t96859_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,0,7,5,8] [] [] t96859 = true := by
  decide +kernel
def t96858 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96858_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,0,7,5,8] [9] [] t96858 = true := by
  decide +kernel
def t96857 : CertTree := (.branch false t135749 [(2,t135750),(5,t135751),(6,t135752)])
theorem t96857_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,0,9,5,7] [] [] t96857 = true := by
  dsimp only [t96857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135749_ok,t135750_ok,t135751_ok,t135752_ok]
  decide +kernel
def t96856 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t96856_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,9,0,5,7] [] [] t96856 = true := by
  decide +kernel
def t96855 : CertTree := (.branch false t135745 [(2,t135746),(6,t135747),(7,t135748)])
theorem t96855_ok : checkTreeNode 11 72 10 [3,1,0,2,6,9,0,0,5,7] [] [] t96855 = true := by
  dsimp only [t96855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135745_ok,t135746_ok,t135747_ok,t135748_ok]
  decide +kernel
def t96854 : CertTree := (.conflictDup 1 4 8 10)
theorem t96854_ok : checkTreeNode 11 72 10 [3,1,9,2,6,0,0,0,5,7] [] [] t96854 = true := by
  decide +kernel
def t96853 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96853_ok : checkTreeNode 11 72 10 [3,1,0,2,6,0,0,0,5,7] [9] [] t96853 = true := by
  decide +kernel
def t96750 : CertTree := (.branch false t135693 [(2,t135694),(3,t135695),(5,t135696)])
theorem t96750_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,7,6,5,4] [] [] t96750 = true := by
  dsimp only [t96750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135693_ok,t135694_ok,t135695_ok,t135696_ok]
  decide +kernel
def t96749 : CertTree := (.branch false t135689 [(2,t135690),(4,t135691),(5,t135692)])
theorem t96749_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,7,6,5,4] [] [] t96749 = true := by
  dsimp only [t96749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135689_ok,t135690_ok,t135691_ok,t135692_ok]
  decide +kernel
def t96748 : CertTree := (.branch false t135685 [(2,t135686),(4,t135687),(6,t135688)])
theorem t96748_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,0,6,5,4] [] [] t96748 = true := by
  dsimp only [t96748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135685_ok,t135686_ok,t135687_ok,t135688_ok]
  decide +kernel
def t96747 : CertTree := (.branch false t135681 [(2,t135682),(3,t135683),(5,t135684)])
theorem t96747_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,8,6,5,4] [] [] t96747 = true := by
  dsimp only [t96747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135681_ok,t135682_ok,t135683_ok,t135684_ok]
  decide +kernel
def t96746 : CertTree := (.branch false t135677 [(2,t135678),(4,t135679),(5,t135680)])
theorem t96746_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,8,6,5,4] [] [] t96746 = true := by
  dsimp only [t96746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135677_ok,t135678_ok,t135679_ok,t135680_ok]
  decide +kernel
def t96745 : CertTree := (.branch false t135673 [(2,t135674),(4,t135675),(6,t135676)])
theorem t96745_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,0,6,5,4] [] [] t96745 = true := by
  dsimp only [t96745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135673_ok,t135674_ok,t135675_ok,t135676_ok]
  decide +kernel
def t96744 : CertTree := (.branch false t135669 [(2,t135670),(3,t135671),(4,t135672)])
theorem t96744_ok : checkTreeNode 11 72 10 [2,1,0,0,0,8,6,7,5,4] [] [] t96744 = true := by
  dsimp only [t96744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135669_ok,t135670_ok,t135671_ok,t135672_ok]
  decide +kernel
def t96743 : CertTree := (.branch false t135665 [(2,t135666),(3,t135667),(5,t135668)])
theorem t96743_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,6,7,5,4] [] [] t96743 = true := by
  dsimp only [t96743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135665_ok,t135666_ok,t135667_ok,t135668_ok]
  decide +kernel
def t96742 : CertTree := (.branch false t135661 [(2,t135662),(4,t135663),(5,t135664)])
theorem t96742_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,6,7,5,4] [] [] t96742 = true := by
  dsimp only [t96742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135661_ok,t135662_ok,t135663_ok,t135664_ok]
  decide +kernel
def t96741 : CertTree := (.branch false t135657 [(2,t135658),(3,t135659),(7,t135660)])
theorem t96741_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,6,0,5,4] [] [] t96741 = true := by
  dsimp only [t96741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135657_ok,t135658_ok,t135659_ok,t135660_ok]
  decide +kernel
def t96740 : CertTree := (.branch false t135653 [(2,t135654),(4,t135655),(7,t135656)])
theorem t96740_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,6,0,5,4] [] [] t96740 = true := by
  dsimp only [t96740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135653_ok,t135654_ok,t135655_ok,t135656_ok]
  decide +kernel
def t96739 : CertTree := (.branch false t135649 [(2,t135650),(3,t135651),(5,t135652)])
theorem t96739_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,6,8,5,4] [] [] t96739 = true := by
  dsimp only [t96739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135649_ok,t135650_ok,t135651_ok,t135652_ok]
  decide +kernel
def t96738 : CertTree := (.branch false t135645 [(2,t135646),(3,t135647),(7,t135648)])
theorem t96738_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,6,0,5,4] [] [] t96738 = true := by
  dsimp only [t96738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135645_ok,t135646_ok,t135647_ok,t135648_ok]
  decide +kernel
def t96737 : CertTree := (.branch false t135641 [(2,t135642),(5,t135643),(7,t135644)])
theorem t96737_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,6,0,5,4] [] [] t96737 = true := by
  dsimp only [t96737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135641_ok,t135642_ok,t135643_ok,t135644_ok]
  decide +kernel
def t96736 : CertTree := (.branch false t135637 [(2,t135638),(4,t135639),(5,t135640)])
theorem t96736_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,6,8,5,4] [] [] t96736 = true := by
  dsimp only [t96736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135637_ok,t135638_ok,t135639_ok,t135640_ok]
  decide +kernel
def t96735 : CertTree := (.branch false t135633 [(2,t135634),(4,t135635),(7,t135636)])
theorem t96735_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,6,0,5,4] [] [] t96735 = true := by
  dsimp only [t96735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135633_ok,t135634_ok,t135635_ok,t135636_ok]
  decide +kernel
def t96734 : CertTree := (.branch false t135629 [(2,t135630),(5,t135631),(7,t135632)])
theorem t96734_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,6,0,5,4] [] [] t96734 = true := by
  dsimp only [t96734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135629_ok,t135630_ok,t135631_ok,t135632_ok]
  decide +kernel
def t59253 : CertTree := (.branch false t96870 [(2,t96871),(4,t96872),(6,t96873)])
theorem t59253_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,8,5,7] [] [] t59253 = true := by
  dsimp only [t59253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96870_ok,t96871_ok,t96872_ok,t96873_ok]
  decide +kernel
def t59252 : CertTree := (.branch false t96866 [(2,t96867),(4,t96868),(7,t96869)])
theorem t59252_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,8,0,5,7] [] [] t59252 = true := by
  dsimp only [t59252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96866_ok,t96867_ok,t96868_ok,t96869_ok]
  decide +kernel
def t59251 : CertTree := (.branch false t96862 [(2,t96863),(6,t96864),(7,t96865)])
theorem t59251_ok : checkTreeNode 11 72 9 [3,1,0,2,8,6,0,0,5,7] [] [] t59251 = true := by
  dsimp only [t59251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96862_ok,t96863_ok,t96864_ok,t96865_ok]
  decide +kernel
def t59250 : CertTree := (.conflictDup 0 3 8 10)
theorem t59250_ok : checkTreeNode 11 72 9 [3,1,8,2,0,6,0,0,5,7] [] [] t59250 = true := by
  decide +kernel
def t59249 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59249_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,0,5,7] [8] [] t59249 = true := by
  decide +kernel
def t59248 : CertTree := (.branch false t96858 [(2,t96859),(4,t96860),(6,t96861)])
theorem t59248_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,7,5,8] [] [] t59248 = true := by
  dsimp only [t59248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96858_ok,t96859_ok,t96860_ok,t96861_ok]
  decide +kernel
def t59247 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t59247_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,8,7,5,0] [] [] t59247 = true := by
  decide +kernel
def t59246 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59246_ok : checkTreeNode 11 72 9 [3,1,0,2,8,6,0,7,5,0] [] [] t59246 = true := by
  decide +kernel
def t59245 : CertTree := (.conflictDup 0 3 7 9)
theorem t59245_ok : checkTreeNode 11 72 9 [3,1,8,2,0,6,0,7,5,0] [] [] t59245 = true := by
  decide +kernel
def t59244 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t59244_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,7,5,0] [8] [] t59244 = true := by
  decide +kernel
def t59243 : CertTree := (.branch false t96853 [(2,t96854),(5,t96855),(6,t96856),(7,t96857)])
theorem t59243_ok : checkTreeNode 11 72 9 [3,1,0,2,6,0,0,0,5,7] [] [] t59243 = true := by
  dsimp only [t59243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96853_ok,t96854_ok,t96855_ok,t96856_ok,t96857_ok]
  decide +kernel
def t59152 : CertTree := (.conflictDup 5 7 7 10)
theorem t59152_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,7,6,5,4] [] [] t59152 = true := by
  decide +kernel
def t59151 : CertTree := (.advance 8 10 t96750)
theorem t59151_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,7,6,5,4] [] [] t59151 = true := by
  dsimp only [t59151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96750_ok]
  decide +kernel
def t59150 : CertTree := (.advance 8 10 t96749)
theorem t59150_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,7,6,5,4] [] [] t59150 = true := by
  dsimp only [t59150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96749_ok]
  decide +kernel
def t59149 : CertTree := (.conflictDup 1 3 8 10)
theorem t59149_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,7,6,5,4] [] [] t59149 = true := by
  decide +kernel
def t59148 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t59148_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,7,6,5,4] [8] [] t59148 = true := by
  decide +kernel
def t59147 : CertTree := (.conflictDup 5 7 7 10)
theorem t59147_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,8,6,5,4] [] [] t59147 = true := by
  decide +kernel
def t59146 : CertTree := (.conflictDup 4 6 7 10)
theorem t59146_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,0,6,5,4] [] [] t59146 = true := by
  decide +kernel
def t59145 : CertTree := (.advance 8 10 t96748)
theorem t59145_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,0,6,5,4] [] [] t59145 = true := by
  dsimp only [t59145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96748_ok]
  decide +kernel
def t59144 : CertTree := (.conflictDup 1 3 8 10)
theorem t59144_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,0,6,5,4] [] [] t59144 = true := by
  decide +kernel
def t59143 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t59143_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,0,6,5,4] [8] [] t59143 = true := by
  decide +kernel
def t59142 : CertTree := (.advance 8 10 t96747)
theorem t59142_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,8,6,5,4] [] [] t59142 = true := by
  dsimp only [t59142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96747_ok]
  decide +kernel
def t59141 : CertTree := (.conflictDup 4 6 7 10)
theorem t59141_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,0,6,5,4] [] [] t59141 = true := by
  decide +kernel
def t59140 : CertTree := (.conflictDup 3 5 7 10)
theorem t59140_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,0,6,5,4] [] [] t59140 = true := by
  decide +kernel
def t59139 : CertTree := (.conflictDup 1 3 8 10)
theorem t59139_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,0,6,5,4] [] [] t59139 = true := by
  decide +kernel
def t59138 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59138_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,0,6,5,4] [8] [] t59138 = true := by
  decide +kernel
def t59137 : CertTree := (.advance 8 10 t96746)
theorem t59137_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,8,6,5,4] [] [] t59137 = true := by
  dsimp only [t59137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96746_ok]
  decide +kernel
def t59136 : CertTree := (.advance 8 10 t96745)
theorem t59136_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,0,6,5,4] [] [] t59136 = true := by
  dsimp only [t59136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96745_ok]
  decide +kernel
def t59135 : CertTree := (.conflictDup 3 5 7 10)
theorem t59135_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,0,6,5,4] [] [] t59135 = true := by
  decide +kernel
def t59134 : CertTree := (.conflictDup 1 3 8 10)
theorem t59134_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,0,6,5,4] [] [] t59134 = true := by
  decide +kernel
def t59133 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59133_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,0,6,5,4] [8] [] t59133 = true := by
  decide +kernel
def t59132 : CertTree := (.advance 8 10 t96744)
theorem t59132_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,6,7,5,4] [] [] t59132 = true := by
  dsimp only [t59132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96744_ok]
  decide +kernel
def t59131 : CertTree := (.advance 8 10 t96743)
theorem t59131_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,6,7,5,4] [] [] t59131 = true := by
  dsimp only [t59131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96743_ok]
  decide +kernel
def t59130 : CertTree := (.advance 8 10 t96742)
theorem t59130_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,6,7,5,4] [] [] t59130 = true := by
  dsimp only [t59130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96742_ok]
  decide +kernel
def t59129 : CertTree := (.conflictDup 1 3 8 10)
theorem t59129_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,6,7,5,4] [] [] t59129 = true := by
  decide +kernel
def t59128 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t59128_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,6,7,5,4] [8] [] t59128 = true := by
  decide +kernel
def t59127 : CertTree := (.conflictDup 5 7 7 9)
theorem t59127_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,6,8,5,4] [] [] t59127 = true := by
  decide +kernel
def t59126 : CertTree := (.advance 8 10 t96741)
theorem t59126_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,6,0,5,4] [] [] t59126 = true := by
  dsimp only [t59126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96741_ok]
  decide +kernel
def t59125 : CertTree := (.advance 8 10 t96740)
theorem t59125_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,6,0,5,4] [] [] t59125 = true := by
  dsimp only [t59125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96740_ok]
  decide +kernel
def t59124 : CertTree := (.conflictDup 1 3 8 10)
theorem t59124_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,6,0,5,4] [] [] t59124 = true := by
  decide +kernel
def t59123 : CertTree := (.dual 10000 [(3333,p 0x42102c91c318818c2),(6667,p 0x2108162108)] [])
theorem t59123_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,6,0,5,4] [8] [] t59123 = true := by
  decide +kernel
def t59122 : CertTree := (.advance 8 10 t96739)
theorem t59122_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,6,8,5,4] [] [] t59122 = true := by
  dsimp only [t59122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96739_ok]
  decide +kernel
def t59121 : CertTree := (.advance 8 10 t96738)
theorem t59121_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,6,0,5,4] [] [] t59121 = true := by
  dsimp only [t59121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96738_ok]
  decide +kernel
def t59120 : CertTree := (.advance 8 10 t96737)
theorem t59120_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,6,0,5,4] [] [] t59120 = true := by
  dsimp only [t59120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96737_ok]
  decide +kernel
def t59119 : CertTree := (.conflictDup 1 3 8 10)
theorem t59119_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,6,0,5,4] [] [] t59119 = true := by
  decide +kernel
def t59118 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d2c418820c2),(1,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59118_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,6,0,5,4] [8] [] t59118 = true := by
  decide +kernel
def t59117 : CertTree := (.advance 8 10 t96736)
theorem t59117_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,6,8,5,4] [] [] t59117 = true := by
  dsimp only [t59117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96736_ok]
  decide +kernel
def t59116 : CertTree := (.advance 8 10 t96735)
theorem t59116_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,6,0,5,4] [] [] t59116 = true := by
  dsimp only [t59116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96735_ok]
  decide +kernel
def t59115 : CertTree := (.advance 8 10 t96734)
theorem t59115_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,6,0,5,4] [] [] t59115 = true := by
  dsimp only [t59115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96734_ok]
  decide +kernel
def t59114 : CertTree := (.conflictDup 1 3 8 10)
theorem t59114_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,6,0,5,4] [] [] t59114 = true := by
  decide +kernel
def t59113 : CertTree := (.dual 10002 [(1667,p 0x54941c79a314824418820c2),(1666,p 0x21081a294a),(1667,p 0x1a294a)] [])
theorem t59113_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,6,0,5,4] [8] [] t59113 = true := by
  decide +kernel
def t30155 : CertTree := (.branch false t59249 [(2,t59250),(4,t59251),(6,t59252),(7,t59253)])
theorem t30155_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,0,5,7] [] [] t30155 = true := by
  dsimp only [t30155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59249_ok,t59250_ok,t59251_ok,t59252_ok,t59253_ok]
  decide +kernel
def t30154 : CertTree := (.branch false t59244 [(2,t59245),(4,t59246),(6,t59247),(9,t59248)])
theorem t30154_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,7,5,0] [] [] t30154 = true := by
  dsimp only [t30154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59244_ok,t59245_ok,t59246_ok,t59247_ok,t59248_ok]
  decide +kernel
def t30153 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30153_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,7,0,5,0] [] [] t30153 = true := by
  decide +kernel
def t30152 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30152_ok : checkTreeNode 11 72 8 [3,1,0,2,7,6,0,0,5,0] [] [] t30152 = true := by
  decide +kernel
def t30151 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30151_ok : checkTreeNode 11 72 8 [3,1,7,2,0,6,0,0,5,0] [] [] t30151 = true := by
  decide +kernel
def t30150 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30150_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,0,5,0] [7] [] t30150 = true := by
  decide +kernel
def t30149 : CertTree := (.advance 3 5 t59243)
theorem t30149_ok : checkTreeNode 11 72 8 [3,1,0,2,6,0,0,0,5,7] [] [] t30149 = true := by
  dsimp only [t30149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59243_ok]
  decide +kernel
def t30148 : CertTree := (.dual 10000 [(1111,p 0x15294914a41544731439882c518828c2),(1111,p 0x1529491e318c),(3334,p 0x5294)] [])
theorem t30148_ok : checkTreeNode 11 72 8 [3,1,0,2,6,0,0,7,5,0] [] [] t30148 = true := by
  decide +kernel
def t30147 : CertTree := (.dual 9 [(1,p 0x1529492a520e44731439882c518828c2),(2,p 0x14a508420318c)] [])
theorem t30147_ok : checkTreeNode 11 72 8 [3,1,0,2,6,0,7,0,5,0] [] [] t30147 = true := by
  decide +kernel
def t30146 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30146_ok : checkTreeNode 11 72 8 [3,1,0,2,6,7,0,0,5,0] [] [] t30146 = true := by
  decide +kernel
def t30145 : CertTree := (.conflictDup 1 3 3 5)
theorem t30145_ok : checkTreeNode 11 72 8 [3,1,7,2,6,0,0,0,5,0] [] [] t30145 = true := by
  decide +kernel
def t30144 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t30144_ok : checkTreeNode 11 72 8 [3,1,0,2,6,0,0,0,5,0] [7] [] t30144 = true := by
  decide +kernel
def t30095 : CertTree := (.branch false t59148 [(2,t59149),(3,t59150),(4,t59151),(5,t59152)])
theorem t30095_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,7,6,5,4] [] [] t30095 = true := by
  dsimp only [t30095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59148_ok,t59149_ok,t59150_ok,t59151_ok,t59152_ok]
  decide +kernel
def t30094 : CertTree := (.branch false t59143 [(2,t59144),(3,t59145),(4,t59146),(6,t59147)])
theorem t30094_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,0,6,5,4] [] [] t30094 = true := by
  dsimp only [t30094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59143_ok,t59144_ok,t59145_ok,t59146_ok,t59147_ok]
  decide +kernel
def t30093 : CertTree := (.branch false t59138 [(2,t59139),(3,t59140),(5,t59141),(6,t59142)])
theorem t30093_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,0,6,5,4] [] [] t30093 = true := by
  dsimp only [t30093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59138_ok,t59139_ok,t59140_ok,t59141_ok,t59142_ok]
  decide +kernel
def t30092 : CertTree := (.branch false t59133 [(2,t59134),(4,t59135),(5,t59136),(6,t59137)])
theorem t30092_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,0,6,5,4] [] [] t30092 = true := by
  dsimp only [t30092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59133_ok,t59134_ok,t59135_ok,t59136_ok,t59137_ok]
  decide +kernel
def t30091 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t30091_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,0,6,5,4] [] [] t30091 = true := by
  decide +kernel
def t30090 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t30090_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,0,6,5,4] [7] [] t30090 = true := by
  decide +kernel
def t30089 : CertTree := (.branch false t59128 [(2,t59129),(3,t59130),(4,t59131),(5,t59132)])
theorem t30089_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,6,7,5,4] [] [] t30089 = true := by
  dsimp only [t30089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59128_ok,t59129_ok,t59130_ok,t59131_ok,t59132_ok]
  decide +kernel
def t30088 : CertTree := (.branch false t59123 [(2,t59124),(3,t59125),(4,t59126),(7,t59127)])
theorem t30088_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,6,0,5,4] [] [] t30088 = true := by
  dsimp only [t30088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59123_ok,t59124_ok,t59125_ok,t59126_ok,t59127_ok]
  decide +kernel
def t30087 : CertTree := (.branch false t59118 [(2,t59119),(3,t59120),(5,t59121),(7,t59122)])
theorem t30087_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,6,0,5,4] [] [] t30087 = true := by
  dsimp only [t30087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59118_ok,t59119_ok,t59120_ok,t59121_ok,t59122_ok]
  decide +kernel
def t30086 : CertTree := (.branch false t59113 [(2,t59114),(4,t59115),(5,t59116),(7,t59117)])
theorem t30086_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,6,0,5,4] [] [] t30086 = true := by
  dsimp only [t30086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59113_ok,t59114_ok,t59115_ok,t59116_ok,t59117_ok]
  decide +kernel
def t30085 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t30085_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,6,0,5,4] [] [] t30085 = true := by
  decide +kernel
def t30084 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t30084_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,6,0,5,4] [7] [] t30084 = true := by
  decide +kernel
def t12406 : CertTree := (.branch false t30150 [(2,t30151),(4,t30152),(6,t30153),(7,t30154),(9,t30155)])
theorem t12406_ok : checkTreeNode 11 72 7 [3,1,0,2,0,6,0,0,5,0] [] [] t12406 = true := by
  dsimp only [t12406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30150_ok,t30151_ok,t30152_ok,t30153_ok,t30154_ok,t30155_ok]
  decide +kernel
def t12405 : CertTree := (.branch false t30144 [(2,t30145),(5,t30146),(6,t30147),(7,t30148),(9,t30149)])
theorem t12405_ok : checkTreeNode 11 72 7 [3,1,0,2,6,0,0,0,5,0] [] [] t12405 = true := by
  dsimp only [t12405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30144_ok,t30145_ok,t30146_ok,t30147_ok,t30148_ok,t30149_ok]
  decide +kernel
def t12404 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t12404_ok : checkTreeNode 11 72 7 [3,1,6,2,0,0,0,0,5,0] [] [] t12404 = true := by
  decide +kernel
def t12403 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t12403_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,0,5,0] [6] [] t12403 = true := by
  decide +kernel
def t12381 : CertTree := (.branch false t30090 [(2,t30091),(3,t30092),(4,t30093),(5,t30094),(6,t30095)])
theorem t12381_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,6,5,4] [] [] t12381 = true := by
  dsimp only [t12381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30090_ok,t30091_ok,t30092_ok,t30093_ok,t30094_ok,t30095_ok]
  decide +kernel
def t12380 : CertTree := (.branch false t30084 [(2,t30085),(3,t30086),(4,t30087),(5,t30088),(7,t30089)])
theorem t12380_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,6,0,5,4] [] [] t12380 = true := by
  dsimp only [t12380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30084_ok,t30085_ok,t30086_ok,t30087_ok,t30088_ok,t30089_ok]
  decide +kernel
end Pure11L72
