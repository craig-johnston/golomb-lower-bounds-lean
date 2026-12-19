import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228915 : CertTree := (.conflictDup 2 4 7 9)
theorem t228915_ok : checkTreeNode 11 72 17 [1,5,8,10,12,3,4,16,2,9] [] [] t228915 = true := by
  decide +kernel
def t228914 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228914_ok : checkTreeNode 11 72 17 [1,5,8,10,12,3,4,0,2,9] [16] [] t228914 = true := by
  decide +kernel
def t226595 : CertTree := (.branch false t228914 [(7,t228915)])
theorem t226595_ok : checkTreeNode 11 72 16 [1,5,8,10,12,3,4,0,2,9] [] [] t226595 = true := by
  dsimp only [t226595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228914_ok,t228915_ok]
  decide +kernel
def t222087 : CertTree := (.conflictDup 2 4 7 10)
theorem t222087_ok : checkTreeNode 11 72 15 [1,5,13,11,9,3,4,14,2,8] [] [] t222087 = true := by
  decide +kernel
def t222086 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222086_ok : checkTreeNode 11 72 15 [1,5,13,11,9,3,4,0,2,8] [14] [] t222086 = true := by
  decide +kernel
def t222085 : CertTree := (.advance 4 6 t226595)
theorem t222085_ok : checkTreeNode 11 72 15 [1,5,8,10,12,3,4,0,2,9] [] [] t222085 = true := by
  dsimp only [t222085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226595_ok]
  decide +kernel
def t222084 : CertTree := (.conflictDup 0 4 6 10)
theorem t222084_ok : checkTreeNode 11 72 15 [1,5,12,14,4,3,13,9,2,8] [] [] t222084 = true := by
  decide +kernel
def t222083 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t222083_ok : checkTreeNode 11 72 15 [1,5,12,0,4,3,13,9,2,8] [14] [] t222083 = true := by
  decide +kernel
def t222082 : CertTree := (.conflictDup 0 4 6 10)
theorem t222082_ok : checkTreeNode 11 72 15 [1,5,12,14,4,3,13,8,2,9] [] [] t222082 = true := by
  decide +kernel
def t222081 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t222081_ok : checkTreeNode 11 72 15 [1,5,12,0,4,3,13,8,2,9] [14] [] t222081 = true := by
  decide +kernel
def t211538 : CertTree := (.conflictDup 1 3 7 10)
theorem t211538_ok : checkTreeNode 11 72 14 [1,9,12,5,11,3,4,13,2,6] [] [] t211538 = true := by
  decide +kernel
def t211537 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211537_ok : checkTreeNode 11 72 14 [1,9,12,5,11,3,4,0,2,6] [13] [] t211537 = true := by
  decide +kernel
def t211536 : CertTree := (.conflictDup 3 6 7 10)
theorem t211536_ok : checkTreeNode 11 72 14 [1,5,0,11,9,3,4,13,2,8] [] [] t211536 = true := by
  decide +kernel
def t211535 : CertTree := (.branch false t222086 [(7,t222087)])
theorem t211535_ok : checkTreeNode 11 72 14 [1,5,13,11,9,3,4,0,2,8] [] [] t211535 = true := by
  dsimp only [t211535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222086_ok,t222087_ok]
  decide +kernel
def t211534 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211534_ok : checkTreeNode 11 72 14 [1,5,0,11,9,3,4,0,2,8] [13] [] t211534 = true := by
  decide +kernel
def t211533 : CertTree := (.conflictDup 4 6 7 9)
theorem t211533_ok : checkTreeNode 11 72 14 [1,5,11,9,12,3,4,13,2,8] [] [] t211533 = true := by
  decide +kernel
def t211532 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211532_ok : checkTreeNode 11 72 14 [1,5,11,9,12,3,4,0,2,8] [13] [] t211532 = true := by
  decide +kernel
def t211531 : CertTree := (.advance 0 3 t222085)
theorem t211531_ok : checkTreeNode 11 72 14 [1,5,8,10,12,3,4,0,2,9] [] [] t211531 = true := by
  dsimp only [t211531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222085_ok]
  decide +kernel
def t211530 : CertTree := (.branch false t222083 [(3,t222084)])
theorem t211530_ok : checkTreeNode 11 72 14 [1,5,12,0,4,3,13,9,2,8] [] [] t211530 = true := by
  dsimp only [t211530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222083_ok,t222084_ok]
  decide +kernel
def t211529 : CertTree := (.conflictDup 1 3 3 5)
theorem t211529_ok : checkTreeNode 11 72 14 [1,5,12,13,4,3,0,9,2,8] [] [] t211529 = true := by
  decide +kernel
def t211528 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t211528_ok : checkTreeNode 11 72 14 [1,5,12,0,4,3,0,9,2,8] [13] [] t211528 = true := by
  decide +kernel
def t211527 : CertTree := (.conflictDup 3 5 7 9)
theorem t211527_ok : checkTreeNode 11 72 14 [1,5,0,11,4,3,9,13,2,8] [] [] t211527 = true := by
  decide +kernel
def t211526 : CertTree := (.conflictDup 1 3 3 6)
theorem t211526_ok : checkTreeNode 11 72 14 [1,5,13,11,4,3,9,0,2,8] [] [] t211526 = true := by
  decide +kernel
def t211525 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211525_ok : checkTreeNode 11 72 14 [1,5,0,11,4,3,9,0,2,8] [13] [] t211525 = true := by
  decide +kernel
def t211524 : CertTree := (.branch false t222081 [(3,t222082)])
theorem t211524_ok : checkTreeNode 11 72 14 [1,5,12,0,4,3,13,8,2,9] [] [] t211524 = true := by
  dsimp only [t211524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222081_ok,t222082_ok]
  decide +kernel
def t211523 : CertTree := (.conflictDup 1 3 3 5)
theorem t211523_ok : checkTreeNode 11 72 14 [1,5,12,13,4,3,0,8,2,9] [] [] t211523 = true := by
  decide +kernel
def t211522 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t211522_ok : checkTreeNode 11 72 14 [1,5,12,0,4,3,0,8,2,9] [13] [] t211522 = true := by
  decide +kernel
def t190832 : CertTree := (.conflictDup 0 3 7 10)
theorem t190832_ok : checkTreeNode 11 72 13 [1,10,9,5,0,3,4,12,2,6] [] [] t190832 = true := by
  decide +kernel
def t190831 : CertTree := (.conflictDup 1 3 4 7)
theorem t190831_ok : checkTreeNode 11 72 13 [1,10,9,5,12,3,4,0,2,6] [] [] t190831 = true := by
  decide +kernel
def t190830 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190830_ok : checkTreeNode 11 72 13 [1,10,9,5,0,3,4,0,2,6] [12] [] t190830 = true := by
  decide +kernel
def t190829 : CertTree := (.conflictDup 4 6 7 9)
theorem t190829_ok : checkTreeNode 11 72 13 [1,9,0,5,11,3,4,12,2,6] [] [] t190829 = true := by
  decide +kernel
def t190828 : CertTree := (.branch false t211537 [(7,t211538)])
theorem t190828_ok : checkTreeNode 11 72 13 [1,9,12,5,11,3,4,0,2,6] [] [] t190828 = true := by
  dsimp only [t190828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211537_ok,t211538_ok]
  decide +kernel
def t190827 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190827_ok : checkTreeNode 11 72 13 [1,9,0,5,11,3,4,0,2,6] [12] [] t190827 = true := by
  decide +kernel
def t190826 : CertTree := (.conflictDup 1 3 7 10)
theorem t190826_ok : checkTreeNode 11 72 13 [1,9,11,5,0,3,4,12,2,6] [] [] t190826 = true := by
  decide +kernel
def t190825 : CertTree := (.conflictDup 1 3 3 6)
theorem t190825_ok : checkTreeNode 11 72 13 [1,9,11,5,12,3,4,0,2,6] [] [] t190825 = true := by
  decide +kernel
def t190824 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190824_ok : checkTreeNode 11 72 13 [1,9,11,5,0,3,4,0,2,6] [12] [] t190824 = true := by
  decide +kernel
def t190823 : CertTree := (.conflictDup 2 4 7 9)
theorem t190823_ok : checkTreeNode 11 72 13 [1,10,5,9,0,3,4,12,2,6] [] [] t190823 = true := by
  decide +kernel
def t190822 : CertTree := (.conflictDup 1 3 4 6)
theorem t190822_ok : checkTreeNode 11 72 13 [1,10,5,9,12,3,4,0,2,6] [] [] t190822 = true := by
  decide +kernel
def t190821 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190821_ok : checkTreeNode 11 72 13 [1,10,5,9,0,3,4,0,2,6] [12] [] t190821 = true := by
  decide +kernel
def t190820 : CertTree := (.conflictDup 1 3 7 9)
theorem t190820_ok : checkTreeNode 11 72 13 [1,9,5,11,0,3,4,12,2,6] [] [] t190820 = true := by
  decide +kernel
def t190819 : CertTree := (.conflictDup 0 3 4 6)
theorem t190819_ok : checkTreeNode 11 72 13 [1,9,5,11,12,3,4,0,2,6] [] [] t190819 = true := by
  decide +kernel
def t190818 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190818_ok : checkTreeNode 11 72 13 [1,9,5,11,0,3,4,0,2,6] [12] [] t190818 = true := by
  decide +kernel
def t190817 : CertTree := (.branch false t211534 [(2,t211535),(7,t211536)])
theorem t190817_ok : checkTreeNode 11 72 13 [1,5,0,11,9,3,4,0,2,8] [] [] t190817 = true := by
  dsimp only [t190817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211534_ok,t211535_ok,t211536_ok]
  decide +kernel
def t190816 : CertTree := (.conflictDup 4 6 7 9)
theorem t190816_ok : checkTreeNode 11 72 13 [1,5,0,9,11,3,4,12,2,8] [] [] t190816 = true := by
  decide +kernel
def t190815 : CertTree := (.conflictDup 0 3 4 7)
theorem t190815_ok : checkTreeNode 11 72 13 [1,5,12,9,11,3,4,0,2,8] [] [] t190815 = true := by
  decide +kernel
def t190814 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190814_ok : checkTreeNode 11 72 13 [1,5,0,9,11,3,4,0,2,8] [12] [] t190814 = true := by
  decide +kernel
def t190813 : CertTree := (.conflictDup 0 4 6 10)
theorem t190813_ok : checkTreeNode 11 72 13 [1,5,11,9,0,3,4,12,2,8] [] [] t190813 = true := by
  decide +kernel
def t190812 : CertTree := (.branch false t211532 [(7,t211533)])
theorem t190812_ok : checkTreeNode 11 72 13 [1,5,11,9,12,3,4,0,2,8] [] [] t190812 = true := by
  dsimp only [t190812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211532_ok,t211533_ok]
  decide +kernel
def t190811 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190811_ok : checkTreeNode 11 72 13 [1,5,11,9,0,3,4,0,2,8] [12] [] t190811 = true := by
  decide +kernel
def t190810 : CertTree := (.conflictDup 1 3 7 9)
theorem t190810_ok : checkTreeNode 11 72 13 [1,5,9,11,0,3,4,12,2,8] [] [] t190810 = true := by
  decide +kernel
def t190809 : CertTree := (.conflictDup 0 3 4 6)
theorem t190809_ok : checkTreeNode 11 72 13 [1,5,9,11,12,3,4,0,2,8] [] [] t190809 = true := by
  decide +kernel
def t190808 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190808_ok : checkTreeNode 11 72 13 [1,5,9,11,0,3,4,0,2,8] [12] [] t190808 = true := by
  decide +kernel
def t190807 : CertTree := (.conflictDup 3 5 6 9)
theorem t190807_ok : checkTreeNode 11 72 13 [1,5,0,8,10,3,4,12,2,9] [] [] t190807 = true := by
  decide +kernel
def t190806 : CertTree := (.conflictDup 1 3 4 7)
theorem t190806_ok : checkTreeNode 11 72 13 [1,5,12,8,10,3,4,0,2,9] [] [] t190806 = true := by
  decide +kernel
def t190805 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190805_ok : checkTreeNode 11 72 13 [1,5,0,8,10,3,4,0,2,9] [12] [] t190805 = true := by
  decide +kernel
def t190804 : CertTree := (.conflictDup 1 4 7 10)
theorem t190804_ok : checkTreeNode 11 72 13 [1,5,10,8,0,3,4,12,2,9] [] [] t190804 = true := by
  decide +kernel
def t190803 : CertTree := (.conflictDup 1 3 4 6)
theorem t190803_ok : checkTreeNode 11 72 13 [1,5,10,8,12,3,4,0,2,9] [] [] t190803 = true := by
  decide +kernel
def t190802 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190802_ok : checkTreeNode 11 72 13 [1,5,10,8,0,3,4,0,2,9] [12] [] t190802 = true := by
  decide +kernel
def t190801 : CertTree := (.conflictDup 1 4 7 10)
theorem t190801_ok : checkTreeNode 11 72 13 [1,5,8,10,0,3,4,12,2,9] [] [] t190801 = true := by
  decide +kernel
def t190800 : CertTree := (.advance 1 3 t211531)
theorem t190800_ok : checkTreeNode 11 72 13 [1,5,8,10,12,3,4,0,2,9] [] [] t190800 = true := by
  dsimp only [t190800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211531_ok]
  decide +kernel
def t190799 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190799_ok : checkTreeNode 11 72 13 [1,5,8,10,0,3,4,0,2,9] [12] [] t190799 = true := by
  decide +kernel
def t190798 : CertTree := (.conflictDup 4 7 7 10)
theorem t190798_ok : checkTreeNode 11 72 13 [1,9,5,0,4,3,12,11,2,6] [] [] t190798 = true := by
  decide +kernel
def t190797 : CertTree := (.conflictDup 3 6 7 10)
theorem t190797_ok : checkTreeNode 11 72 13 [1,9,5,12,4,3,0,11,2,6] [] [] t190797 = true := by
  decide +kernel
def t190796 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t190796_ok : checkTreeNode 11 72 13 [1,9,5,0,4,3,0,11,2,6] [12] [] t190796 = true := by
  decide +kernel
def t190795 : CertTree := (.conflictDup 4 7 7 10)
theorem t190795_ok : checkTreeNode 11 72 13 [1,5,0,0,4,3,12,9,2,8] [] [] t190795 = true := by
  decide +kernel
def t190794 : CertTree := (.conflictDup 3 6 7 10)
theorem t190794_ok : checkTreeNode 11 72 13 [1,5,0,12,4,3,0,9,2,8] [] [] t190794 = true := by
  decide +kernel
def t190793 : CertTree := (.branch false t211528 [(3,t211529),(6,t211530)])
theorem t190793_ok : checkTreeNode 11 72 13 [1,5,12,0,4,3,0,9,2,8] [] [] t190793 = true := by
  dsimp only [t190793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211528_ok,t211529_ok,t211530_ok]
  decide +kernel
def t190792 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t190792_ok : checkTreeNode 11 72 13 [1,5,0,0,4,3,0,9,2,8] [12] [] t190792 = true := by
  decide +kernel
def t190791 : CertTree := (.branch false t211525 [(2,t211526),(7,t211527)])
theorem t190791_ok : checkTreeNode 11 72 13 [1,5,0,11,4,3,9,0,2,8] [] [] t190791 = true := by
  dsimp only [t190791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211525_ok,t211526_ok,t211527_ok]
  decide +kernel
def t190790 : CertTree := (.conflictDup 5 7 7 9)
theorem t190790_ok : checkTreeNode 11 72 13 [1,5,0,9,4,3,11,12,2,8] [] [] t190790 = true := by
  decide +kernel
def t190789 : CertTree := (.conflictDup 0 3 4 7)
theorem t190789_ok : checkTreeNode 11 72 13 [1,5,12,9,4,3,11,0,2,8] [] [] t190789 = true := by
  decide +kernel
def t190788 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190788_ok : checkTreeNode 11 72 13 [1,5,0,9,4,3,11,0,2,8] [12] [] t190788 = true := by
  decide +kernel
def t190787 : CertTree := (.conflictDup 0 3 5 7)
theorem t190787_ok : checkTreeNode 11 72 13 [1,5,9,0,4,3,12,11,2,8] [] [] t190787 = true := by
  decide +kernel
def t190786 : CertTree := (.conflictDup 2 4 7 10)
theorem t190786_ok : checkTreeNode 11 72 13 [1,5,9,12,4,3,0,11,2,8] [] [] t190786 = true := by
  decide +kernel
def t190785 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t190785_ok : checkTreeNode 11 72 13 [1,5,9,0,4,3,0,11,2,8] [12] [] t190785 = true := by
  decide +kernel
def t190784 : CertTree := (.conflictDup 4 7 7 10)
theorem t190784_ok : checkTreeNode 11 72 13 [1,5,0,0,4,3,12,8,2,9] [] [] t190784 = true := by
  decide +kernel
def t190783 : CertTree := (.conflictDup 3 6 7 10)
theorem t190783_ok : checkTreeNode 11 72 13 [1,5,0,12,4,3,0,8,2,9] [] [] t190783 = true := by
  decide +kernel
def t190782 : CertTree := (.branch false t211522 [(3,t211523),(6,t211524)])
theorem t190782_ok : checkTreeNode 11 72 13 [1,5,12,0,4,3,0,8,2,9] [] [] t190782 = true := by
  dsimp only [t190782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211522_ok,t211523_ok,t211524_ok]
  decide +kernel
def t190781 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t190781_ok : checkTreeNode 11 72 13 [1,5,0,0,4,3,0,8,2,9] [12] [] t190781 = true := by
  decide +kernel
def t161156 : CertTree := (.branch false t190830 [(4,t190831),(7,t190832)])
theorem t161156_ok : checkTreeNode 11 72 12 [1,10,9,5,0,3,4,0,2,6] [] [] t161156 = true := by
  dsimp only [t161156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190830_ok,t190831_ok,t190832_ok]
  decide +kernel
def t161155 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161155_ok : checkTreeNode 11 72 12 [1,9,0,5,0,3,4,11,2,6] [] [] t161155 = true := by
  decide +kernel
def t161154 : CertTree := (.branch false t190827 [(2,t190828),(7,t190829)])
theorem t161154_ok : checkTreeNode 11 72 12 [1,9,0,5,11,3,4,0,2,6] [] [] t161154 = true := by
  dsimp only [t161154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190827_ok,t190828_ok,t190829_ok]
  decide +kernel
def t161153 : CertTree := (.branch false t190824 [(4,t190825),(7,t190826)])
theorem t161153_ok : checkTreeNode 11 72 12 [1,9,11,5,0,3,4,0,2,6] [] [] t161153 = true := by
  dsimp only [t161153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190824_ok,t190825_ok,t190826_ok]
  decide +kernel
def t161152 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161152_ok : checkTreeNode 11 72 12 [1,9,0,5,0,3,4,0,2,6] [11] [] t161152 = true := by
  decide +kernel
def t161151 : CertTree := (.conflictDup 3 5 7 10)
theorem t161151_ok : checkTreeNode 11 72 12 [1,0,5,10,9,3,4,11,2,6] [] [] t161151 = true := by
  decide +kernel
def t161150 : CertTree := (.conflictDup 1 3 4 7)
theorem t161150_ok : checkTreeNode 11 72 12 [1,11,5,10,9,3,4,0,2,6] [] [] t161150 = true := by
  decide +kernel
def t161149 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161149_ok : checkTreeNode 11 72 12 [1,0,5,10,9,3,4,0,2,6] [11] [] t161149 = true := by
  decide +kernel
def t161148 : CertTree := (.conflictDup 3 5 7 10)
theorem t161148_ok : checkTreeNode 11 72 12 [1,0,5,9,10,3,4,11,2,6] [] [] t161148 = true := by
  decide +kernel
def t161147 : CertTree := (.conflictDup 0 3 4 7)
theorem t161147_ok : checkTreeNode 11 72 12 [1,11,5,9,10,3,4,0,2,6] [] [] t161147 = true := by
  decide +kernel
def t161146 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161146_ok : checkTreeNode 11 72 12 [1,0,5,9,10,3,4,0,2,6] [11] [] t161146 = true := by
  decide +kernel
def t161145 : CertTree := (.branch false t190821 [(4,t190822),(7,t190823)])
theorem t161145_ok : checkTreeNode 11 72 12 [1,10,5,9,0,3,4,0,2,6] [] [] t161145 = true := by
  dsimp only [t161145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190821_ok,t190822_ok,t190823_ok]
  decide +kernel
def t161144 : CertTree := (.conflictDup 0 3 6 8)
theorem t161144_ok : checkTreeNode 11 72 12 [1,9,5,0,0,3,4,11,2,6] [] [] t161144 = true := by
  decide +kernel
def t161143 : CertTree := (.conflictDup 1 3 4 6)
theorem t161143_ok : checkTreeNode 11 72 12 [1,9,5,0,11,3,4,0,2,6] [] [] t161143 = true := by
  decide +kernel
def t161142 : CertTree := (.branch false t190818 [(4,t190819),(7,t190820)])
theorem t161142_ok : checkTreeNode 11 72 12 [1,9,5,11,0,3,4,0,2,6] [] [] t161142 = true := by
  dsimp only [t161142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190818_ok,t190819_ok,t190820_ok]
  decide +kernel
def t161141 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t161141_ok : checkTreeNode 11 72 12 [1,9,5,0,0,3,4,0,2,6] [11] [] t161141 = true := by
  decide +kernel
def t161140 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t161140_ok : checkTreeNode 11 72 12 [1,5,0,0,9,3,4,11,2,8] [] [] t161140 = true := by
  decide +kernel
def t161139 : CertTree := (.advance 4 6 t190817)
theorem t161139_ok : checkTreeNode 11 72 12 [1,5,0,11,9,3,4,0,2,8] [] [] t161139 = true := by
  dsimp only [t161139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190817_ok]
  decide +kernel
def t161138 : CertTree := (.conflictDup 1 3 4 7)
theorem t161138_ok : checkTreeNode 11 72 12 [1,5,11,0,9,3,4,0,2,8] [] [] t161138 = true := by
  decide +kernel
def t161137 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t161137_ok : checkTreeNode 11 72 12 [1,5,0,0,9,3,4,0,2,8] [11] [] t161137 = true := by
  decide +kernel
def t161136 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161136_ok : checkTreeNode 11 72 12 [1,5,0,9,0,3,4,11,2,8] [] [] t161136 = true := by
  decide +kernel
def t161135 : CertTree := (.branch false t190814 [(2,t190815),(7,t190816)])
theorem t161135_ok : checkTreeNode 11 72 12 [1,5,0,9,11,3,4,0,2,8] [] [] t161135 = true := by
  dsimp only [t161135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190814_ok,t190815_ok,t190816_ok]
  decide +kernel
def t161134 : CertTree := (.branch false t190811 [(4,t190812),(7,t190813)])
theorem t161134_ok : checkTreeNode 11 72 12 [1,5,11,9,0,3,4,0,2,8] [] [] t161134 = true := by
  dsimp only [t161134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190811_ok,t190812_ok,t190813_ok]
  decide +kernel
def t161133 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161133_ok : checkTreeNode 11 72 12 [1,5,0,9,0,3,4,0,2,8] [11] [] t161133 = true := by
  decide +kernel
def t161132 : CertTree := (.conflictDup 0 3 6 8)
theorem t161132_ok : checkTreeNode 11 72 12 [1,5,9,0,0,3,4,11,2,8] [] [] t161132 = true := by
  decide +kernel
def t161131 : CertTree := (.conflictDup 1 3 4 6)
theorem t161131_ok : checkTreeNode 11 72 12 [1,5,9,0,11,3,4,0,2,8] [] [] t161131 = true := by
  decide +kernel
def t161130 : CertTree := (.branch false t190808 [(4,t190809),(7,t190810)])
theorem t161130_ok : checkTreeNode 11 72 12 [1,5,9,11,0,3,4,0,2,8] [] [] t161130 = true := by
  dsimp only [t161130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190808_ok,t190809_ok,t190810_ok]
  decide +kernel
def t161129 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t161129_ok : checkTreeNode 11 72 12 [1,5,9,0,0,3,4,0,2,8] [11] [] t161129 = true := by
  decide +kernel
def t161128 : CertTree := (.branch false t190805 [(2,t190806),(7,t190807)])
theorem t161128_ok : checkTreeNode 11 72 12 [1,5,0,8,10,3,4,0,2,9] [] [] t161128 = true := by
  dsimp only [t161128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190805_ok,t190806_ok,t190807_ok]
  decide +kernel
def t161127 : CertTree := (.branch false t190802 [(4,t190803),(7,t190804)])
theorem t161127_ok : checkTreeNode 11 72 12 [1,5,10,8,0,3,4,0,2,9] [] [] t161127 = true := by
  dsimp only [t161127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190802_ok,t190803_ok,t190804_ok]
  decide +kernel
def t161126 : CertTree := (.branch false t190799 [(4,t190800),(7,t190801)])
theorem t161126_ok : checkTreeNode 11 72 12 [1,5,8,10,0,3,4,0,2,9] [] [] t161126 = true := by
  dsimp only [t161126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190799_ok,t190800_ok,t190801_ok]
  decide +kernel
def t161125 : CertTree := (.branch false t190796 [(3,t190797),(6,t190798)])
theorem t161125_ok : checkTreeNode 11 72 12 [1,9,5,0,4,3,0,11,2,6] [] [] t161125 = true := by
  dsimp only [t161125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190796_ok,t190797_ok,t190798_ok]
  decide +kernel
def t161124 : CertTree := (.conflictDup 1 3 5 7)
theorem t161124_ok : checkTreeNode 11 72 12 [1,9,5,0,4,3,11,0,2,6] [] [] t161124 = true := by
  decide +kernel
def t161123 : CertTree := (.conflictDup 0 3 3 5)
theorem t161123_ok : checkTreeNode 11 72 12 [1,9,5,11,4,3,0,0,2,6] [] [] t161123 = true := by
  decide +kernel
def t161122 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t161122_ok : checkTreeNode 11 72 12 [1,9,5,0,4,3,0,0,2,6] [11] [] t161122 = true := by
  decide +kernel
def t161121 : CertTree := (.branch false t190792 [(2,t190793),(3,t190794),(6,t190795)])
theorem t161121_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,0,9,2,8] [] [] t161121 = true := by
  dsimp only [t161121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190792_ok,t190793_ok,t190794_ok,t190795_ok]
  decide +kernel
def t161120 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t161120_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,9,11,2,8] [] [] t161120 = true := by
  decide +kernel
def t161119 : CertTree := (.advance 5 7 t190791)
theorem t161119_ok : checkTreeNode 11 72 12 [1,5,0,11,4,3,9,0,2,8] [] [] t161119 = true := by
  dsimp only [t161119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190791_ok]
  decide +kernel
def t161118 : CertTree := (.conflictDup 1 3 4 7)
theorem t161118_ok : checkTreeNode 11 72 12 [1,5,11,0,4,3,9,0,2,8] [] [] t161118 = true := by
  decide +kernel
def t161117 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t161117_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,9,0,2,8] [11] [] t161117 = true := by
  decide +kernel
def t161116 : CertTree := (.conflictDup 3 5 7 9)
theorem t161116_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,0,11,2,8] [] [] t161116 = true := by
  decide +kernel
def t161115 : CertTree := (.branch false t190788 [(2,t190789),(7,t190790)])
theorem t161115_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,11,0,2,8] [] [] t161115 = true := by
  dsimp only [t161115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190788_ok,t190789_ok,t190790_ok]
  decide +kernel
def t161114 : CertTree := (.conflictDup 1 3 3 6)
theorem t161114_ok : checkTreeNode 11 72 12 [1,5,11,9,4,3,0,0,2,8] [] [] t161114 = true := by
  decide +kernel
def t161113 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t161113_ok : checkTreeNode 11 72 12 [1,5,0,9,4,3,0,0,2,8] [11] [] t161113 = true := by
  decide +kernel
def t161112 : CertTree := (.branch false t190785 [(3,t190786),(6,t190787)])
theorem t161112_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,0,11,2,8] [] [] t161112 = true := by
  dsimp only [t161112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190785_ok,t190786_ok,t190787_ok]
  decide +kernel
def t161111 : CertTree := (.conflictDup 1 3 5 7)
theorem t161111_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,11,0,2,8] [] [] t161111 = true := by
  decide +kernel
def t161110 : CertTree := (.conflictDup 0 3 3 5)
theorem t161110_ok : checkTreeNode 11 72 12 [1,5,9,11,4,3,0,0,2,8] [] [] t161110 = true := by
  decide +kernel
def t161109 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t161109_ok : checkTreeNode 11 72 12 [1,5,9,0,4,3,0,0,2,8] [11] [] t161109 = true := by
  decide +kernel
def t161108 : CertTree := (.branch false t190781 [(2,t190782),(3,t190783),(6,t190784)])
theorem t161108_ok : checkTreeNode 11 72 12 [1,5,0,0,4,3,0,8,2,9] [] [] t161108 = true := by
  dsimp only [t161108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190781_ok,t190782_ok,t190783_ok,t190784_ok]
  decide +kernel
def t124788 : CertTree := (.conflictDup 2 4 6 8)
theorem t124788_ok : checkTreeNode 11 72 11 [1,0,9,5,0,3,4,10,2,6] [] [] t124788 = true := by
  decide +kernel
def t124787 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t124787_ok : checkTreeNode 11 72 11 [1,0,9,5,10,3,4,0,2,6] [] [] t124787 = true := by
  decide +kernel
def t124786 : CertTree := (.advance 0 2 t161156)
theorem t124786_ok : checkTreeNode 11 72 11 [1,10,9,5,0,3,4,0,2,6] [] [] t124786 = true := by
  dsimp only [t124786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161156_ok]
  decide +kernel
def t124785 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124785_ok : checkTreeNode 11 72 11 [1,0,9,5,0,3,4,0,2,6] [10] [] t124785 = true := by
  decide +kernel
def t124784 : CertTree := (.branch false t161152 [(2,t161153),(4,t161154),(7,t161155)])
theorem t124784_ok : checkTreeNode 11 72 11 [1,9,0,5,0,3,4,0,2,6] [] [] t124784 = true := by
  dsimp only [t124784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161152_ok,t161153_ok,t161154_ok,t161155_ok]
  decide +kernel
def t124783 : CertTree := (.conflictDup 4 6 7 9)
theorem t124783_ok : checkTreeNode 11 72 11 [1,0,5,0,9,3,4,10,2,6] [] [] t124783 = true := by
  decide +kernel
def t124782 : CertTree := (.branch false t161149 [(1,t161150),(7,t161151)])
theorem t124782_ok : checkTreeNode 11 72 11 [1,0,5,10,9,3,4,0,2,6] [] [] t124782 = true := by
  dsimp only [t124782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161149_ok,t161150_ok,t161151_ok]
  decide +kernel
def t124781 : CertTree := (.conflictDup 0 3 4 7)
theorem t124781_ok : checkTreeNode 11 72 11 [1,10,5,0,9,3,4,0,2,6] [] [] t124781 = true := by
  decide +kernel
def t124780 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t124780_ok : checkTreeNode 11 72 11 [1,0,5,0,9,3,4,0,2,6] [10] [] t124780 = true := by
  decide +kernel
def t124779 : CertTree := (.conflictDup 2 4 6 8)
theorem t124779_ok : checkTreeNode 11 72 11 [1,0,5,9,0,3,4,10,2,6] [] [] t124779 = true := by
  decide +kernel
def t124778 : CertTree := (.branch false t161146 [(1,t161147),(7,t161148)])
theorem t124778_ok : checkTreeNode 11 72 11 [1,0,5,9,10,3,4,0,2,6] [] [] t124778 = true := by
  dsimp only [t124778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161146_ok,t161147_ok,t161148_ok]
  decide +kernel
def t124777 : CertTree := (.advance 0 2 t161145)
theorem t124777_ok : checkTreeNode 11 72 11 [1,10,5,9,0,3,4,0,2,6] [] [] t124777 = true := by
  dsimp only [t124777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161145_ok]
  decide +kernel
def t124776 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124776_ok : checkTreeNode 11 72 11 [1,0,5,9,0,3,4,0,2,6] [10] [] t124776 = true := by
  decide +kernel
def t124775 : CertTree := (.branch false t161141 [(3,t161142),(4,t161143),(7,t161144)])
theorem t124775_ok : checkTreeNode 11 72 11 [1,9,5,0,0,3,4,0,2,6] [] [] t124775 = true := by
  dsimp only [t124775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161141_ok,t161142_ok,t161143_ok,t161144_ok]
  decide +kernel
def t124774 : CertTree := (.branch false t161137 [(2,t161138),(3,t161139),(7,t161140)])
theorem t124774_ok : checkTreeNode 11 72 11 [1,5,0,0,9,3,4,0,2,8] [] [] t124774 = true := by
  dsimp only [t124774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161137_ok,t161138_ok,t161139_ok,t161140_ok]
  decide +kernel
def t124773 : CertTree := (.branch false t161133 [(2,t161134),(4,t161135),(7,t161136)])
theorem t124773_ok : checkTreeNode 11 72 11 [1,5,0,9,0,3,4,0,2,8] [] [] t124773 = true := by
  dsimp only [t124773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161133_ok,t161134_ok,t161135_ok,t161136_ok]
  decide +kernel
def t124772 : CertTree := (.branch false t161129 [(3,t161130),(4,t161131),(7,t161132)])
theorem t124772_ok : checkTreeNode 11 72 11 [1,5,9,0,0,3,4,0,2,8] [] [] t124772 = true := by
  dsimp only [t124772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161129_ok,t161130_ok,t161131_ok,t161132_ok]
  decide +kernel
def t124771 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124771_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,4,10,2,9] [] [] t124771 = true := by
  decide +kernel
def t124770 : CertTree := (.advance 8 10 t161128)
theorem t124770_ok : checkTreeNode 11 72 11 [1,5,0,8,10,3,4,0,2,9] [] [] t124770 = true := by
  dsimp only [t124770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161128_ok]
  decide +kernel
def t124769 : CertTree := (.advance 8 10 t161127)
theorem t124769_ok : checkTreeNode 11 72 11 [1,5,10,8,0,3,4,0,2,9] [] [] t124769 = true := by
  dsimp only [t124769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161127_ok]
  decide +kernel
def t124768 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t124768_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,4,0,2,9] [10] [] t124768 = true := by
  decide +kernel
def t124767 : CertTree := (.conflictDup 0 3 6 8)
theorem t124767_ok : checkTreeNode 11 72 11 [1,5,8,0,0,3,4,10,2,9] [] [] t124767 = true := by
  decide +kernel
def t124766 : CertTree := (.conflictDup 1 3 4 6)
theorem t124766_ok : checkTreeNode 11 72 11 [1,5,8,0,10,3,4,0,2,9] [] [] t124766 = true := by
  decide +kernel
def t124765 : CertTree := (.advance 8 10 t161126)
theorem t124765_ok : checkTreeNode 11 72 11 [1,5,8,10,0,3,4,0,2,9] [] [] t124765 = true := by
  dsimp only [t124765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161126_ok]
  decide +kernel
def t124764 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t124764_ok : checkTreeNode 11 72 11 [1,5,8,0,0,3,4,0,2,9] [10] [] t124764 = true := by
  decide +kernel
def t124763 : CertTree := (.conflictDup 4 7 7 10)
theorem t124763_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,10,9,2,6] [] [] t124763 = true := by
  decide +kernel
def t124762 : CertTree := (.conflictDup 3 6 7 10)
theorem t124762_ok : checkTreeNode 11 72 11 [1,0,5,10,4,3,0,9,2,6] [] [] t124762 = true := by
  decide +kernel
def t124761 : CertTree := (.conflictDup 0 2 7 9)
theorem t124761_ok : checkTreeNode 11 72 11 [1,10,5,0,4,3,0,9,2,6] [] [] t124761 = true := by
  decide +kernel
def t124760 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124760_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,0,9,2,6] [10] [] t124760 = true := by
  decide +kernel
def t124759 : CertTree := (.conflictDup 5 7 7 9)
theorem t124759_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,9,10,2,6] [] [] t124759 = true := by
  decide +kernel
def t124758 : CertTree := (.dual 9998 [(833,p 0x54a41c520c25051a3082),(417,p 0x25080e1882)] [])
theorem t124758_ok : checkTreeNode 11 72 11 [1,0,5,10,4,3,9,0,2,6] [] [] t124758 = true := by
  decide +kernel
def t124757 : CertTree := (.conflictDup 0 3 4 7)
theorem t124757_ok : checkTreeNode 11 72 11 [1,10,5,0,4,3,9,0,2,6] [] [] t124757 = true := by
  decide +kernel
def t124756 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t124756_ok : checkTreeNode 11 72 11 [1,0,5,0,4,3,9,0,2,6] [10] [] t124756 = true := by
  decide +kernel
def t124755 : CertTree := (.branch false t161122 [(3,t161123),(6,t161124),(7,t161125)])
theorem t124755_ok : checkTreeNode 11 72 11 [1,9,5,0,4,3,0,0,2,6] [] [] t124755 = true := by
  dsimp only [t124755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161122_ok,t161123_ok,t161124_ok,t161125_ok]
  decide +kernel
def t124754 : CertTree := (.advance 7 9 t161121)
theorem t124754_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,0,9,2,8] [] [] t124754 = true := by
  dsimp only [t124754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161121_ok]
  decide +kernel
def t124753 : CertTree := (.branch false t161117 [(2,t161118),(3,t161119),(7,t161120)])
theorem t124753_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,9,0,2,8] [] [] t124753 = true := by
  dsimp only [t124753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161117_ok,t161118_ok,t161119_ok,t161120_ok]
  decide +kernel
def t124752 : CertTree := (.branch false t161113 [(2,t161114),(6,t161115),(7,t161116)])
theorem t124752_ok : checkTreeNode 11 72 11 [1,5,0,9,4,3,0,0,2,8] [] [] t124752 = true := by
  dsimp only [t124752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161113_ok,t161114_ok,t161115_ok,t161116_ok]
  decide +kernel
def t124751 : CertTree := (.branch false t161109 [(3,t161110),(6,t161111),(7,t161112)])
theorem t124751_ok : checkTreeNode 11 72 11 [1,5,9,0,4,3,0,0,2,8] [] [] t124751 = true := by
  dsimp only [t124751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161109_ok,t161110_ok,t161111_ok,t161112_ok]
  decide +kernel
def t124750 : CertTree := (.advance 8 10 t161108)
theorem t124750_ok : checkTreeNode 11 72 11 [1,5,0,0,4,3,0,8,2,9] [] [] t124750 = true := by
  dsimp only [t124750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161108_ok]
  decide +kernel
def t85881 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t85881_ok : checkTreeNode 11 72 10 [1,0,0,5,0,3,4,9,2,6] [] [] t85881 = true := by
  decide +kernel
def t85880 : CertTree := (.dual 28 [(1,p 0x2a520e290614828941079e3882),(1,p 0x2a520e290614828941079a3082)] [])
theorem t85880_ok : checkTreeNode 11 72 10 [1,0,0,5,9,3,4,0,2,6] [] [] t85880 = true := by
  decide +kernel
def t85879 : CertTree := (.branch false t124785 [(1,t124786),(4,t124787),(7,t124788)])
theorem t85879_ok : checkTreeNode 11 72 10 [1,0,9,5,0,3,4,0,2,6] [] [] t85879 = true := by
  dsimp only [t85879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124785_ok,t124786_ok,t124787_ok,t124788_ok]
  decide +kernel
def t85878 : CertTree := (.advance 0 2 t124784)
theorem t85878_ok : checkTreeNode 11 72 10 [1,9,0,5,0,3,4,0,2,6] [] [] t85878 = true := by
  dsimp only [t85878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124784_ok]
  decide +kernel
def t85877 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t85877_ok : checkTreeNode 11 72 10 [1,0,0,5,0,3,4,0,2,6] [9] [] t85877 = true := by
  decide +kernel
def t85876 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t85876_ok : checkTreeNode 11 72 10 [1,0,5,0,0,3,4,9,2,6] [] [] t85876 = true := by
  decide +kernel
def t85875 : CertTree := (.branch false t124780 [(1,t124781),(3,t124782),(7,t124783)])
theorem t85875_ok : checkTreeNode 11 72 10 [1,0,5,0,9,3,4,0,2,6] [] [] t85875 = true := by
  dsimp only [t85875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124780_ok,t124781_ok,t124782_ok,t124783_ok]
  decide +kernel
def t85874 : CertTree := (.branch false t124776 [(1,t124777),(4,t124778),(7,t124779)])
theorem t85874_ok : checkTreeNode 11 72 10 [1,0,5,9,0,3,4,0,2,6] [] [] t85874 = true := by
  dsimp only [t85874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124776_ok,t124777_ok,t124778_ok,t124779_ok]
  decide +kernel
def t85873 : CertTree := (.advance 0 2 t124775)
theorem t85873_ok : checkTreeNode 11 72 10 [1,9,5,0,0,3,4,0,2,6] [] [] t85873 = true := by
  dsimp only [t85873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124775_ok]
  decide +kernel
def t85872 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t85872_ok : checkTreeNode 11 72 10 [1,0,5,0,0,3,4,0,2,6] [9] [] t85872 = true := by
  decide +kernel
def t85871 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t85871_ok : checkTreeNode 11 72 10 [1,5,0,0,0,3,4,9,2,8] [] [] t85871 = true := by
  decide +kernel
def t85870 : CertTree := (.advance 8 10 t124774)
theorem t85870_ok : checkTreeNode 11 72 10 [1,5,0,0,9,3,4,0,2,8] [] [] t85870 = true := by
  dsimp only [t85870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124774_ok]
  decide +kernel
def t85869 : CertTree := (.advance 8 10 t124773)
theorem t85869_ok : checkTreeNode 11 72 10 [1,5,0,9,0,3,4,0,2,8] [] [] t85869 = true := by
  dsimp only [t85869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124773_ok]
  decide +kernel
def t85868 : CertTree := (.advance 8 10 t124772)
theorem t85868_ok : checkTreeNode 11 72 10 [1,5,9,0,0,3,4,0,2,8] [] [] t85868 = true := by
  dsimp only [t85868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124772_ok]
  decide +kernel
def t85867 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t85867_ok : checkTreeNode 11 72 10 [1,5,0,0,0,3,4,0,2,8] [9] [] t85867 = true := by
  decide +kernel
def t85866 : CertTree := (.conflictDup 4 6 8 10)
theorem t85866_ok : checkTreeNode 11 72 10 [1,5,0,0,8,3,4,0,2,9] [] [] t85866 = true := by
  decide +kernel
def t85865 : CertTree := (.conflictDup 4 6 7 9)
theorem t85865_ok : checkTreeNode 11 72 10 [1,5,0,0,8,3,4,9,2,0] [] [] t85865 = true := by
  decide +kernel
def t85864 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t85864_ok : checkTreeNode 11 72 10 [1,5,0,9,8,3,4,0,2,0] [] [] t85864 = true := by
  decide +kernel
def t85863 : CertTree := (.conflictDup 0 3 4 7)
theorem t85863_ok : checkTreeNode 11 72 10 [1,5,9,0,8,3,4,0,2,0] [] [] t85863 = true := by
  decide +kernel
def t85862 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t85862_ok : checkTreeNode 11 72 10 [1,5,0,0,8,3,4,0,2,0] [9] [] t85862 = true := by
  decide +kernel
def t85861 : CertTree := (.branch false t124768 [(2,t124769),(4,t124770),(7,t124771)])
theorem t85861_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,4,0,2,9] [] [] t85861 = true := by
  dsimp only [t85861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124768_ok,t124769_ok,t124770_ok,t124771_ok]
  decide +kernel
def t85860 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t85860_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,4,9,2,0] [] [] t85860 = true := by
  decide +kernel
def t85859 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t85859_ok : checkTreeNode 11 72 10 [1,5,0,8,9,3,4,0,2,0] [] [] t85859 = true := by
  decide +kernel
def t85858 : CertTree := (.dual 4999 [(156,p 0xa94a49529071483131ca40e51872883942),(469,p 0x1529492a4a0e25061e3148)] [])
theorem t85858_ok : checkTreeNode 11 72 10 [1,5,9,8,0,3,4,0,2,0] [] [] t85858 = true := by
  decide +kernel
def t85857 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t85857_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,4,0,2,0] [9] [] t85857 = true := by
  decide +kernel
def t85856 : CertTree := (.branch false t124764 [(3,t124765),(4,t124766),(7,t124767)])
theorem t85856_ok : checkTreeNode 11 72 10 [1,5,8,0,0,3,4,0,2,9] [] [] t85856 = true := by
  dsimp only [t85856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124764_ok,t124765_ok,t124766_ok,t124767_ok]
  decide +kernel
def t85855 : CertTree := (.conflictDup 1 3 6 8)
theorem t85855_ok : checkTreeNode 11 72 10 [1,5,8,0,0,3,4,9,2,0] [] [] t85855 = true := by
  decide +kernel
def t85854 : CertTree := (.dual 10000 [(588,p 0xa94a495290714830841478c41852082902),(1373,p 0x2a52924c841c2108),(2157,p 0x54a5242108)] [])
theorem t85854_ok : checkTreeNode 11 72 10 [1,5,8,0,9,3,4,0,2,0] [] [] t85854 = true := by
  decide +kernel
def t85853 : CertTree := (.dual 4999 [(156,p 0xa94a49529071483131ca40e51872883942),(469,p 0x1529492a4a0e25061e3148)] [])
theorem t85853_ok : checkTreeNode 11 72 10 [1,5,8,9,0,3,4,0,2,0] [] [] t85853 = true := by
  decide +kernel
def t85852 : CertTree := (.dual 30 [(1,p 0x1529492a520e29062278c41852082902),(2,p 0x1529492a520e21061e68a41842082102),(2,p 0x2a529229081a2908),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t85852_ok : checkTreeNode 11 72 10 [1,5,8,0,0,3,4,0,2,0] [9] [] t85852 = true := by
  decide +kernel
def t85851 : CertTree := (.branch false t124760 [(1,t124761),(3,t124762),(6,t124763)])
theorem t85851_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,0,9,2,6] [] [] t85851 = true := by
  dsimp only [t85851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124760_ok,t124761_ok,t124762_ok,t124763_ok]
  decide +kernel
def t85850 : CertTree := (.branch false t124756 [(1,t124757),(3,t124758),(7,t124759)])
theorem t85850_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,9,0,2,6] [] [] t85850 = true := by
  dsimp only [t85850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124756_ok,t124757_ok,t124758_ok,t124759_ok]
  decide +kernel
def t85849 : CertTree := (.dual 9998 [(333,p 0x2aa94730a39441c81ce31a3082),(1667,p 0xa9e39cc1ce50e1882)] [])
theorem t85849_ok : checkTreeNode 11 72 10 [1,0,5,9,4,3,0,0,2,6] [] [] t85849 = true := by
  decide +kernel
def t85848 : CertTree := (.advance 0 2 t124755)
theorem t85848_ok : checkTreeNode 11 72 10 [1,9,5,0,4,3,0,0,2,6] [] [] t85848 = true := by
  dsimp only [t85848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124755_ok]
  decide +kernel
def t85847 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85847_ok : checkTreeNode 11 72 10 [1,0,5,0,4,3,0,0,2,6] [9] [] t85847 = true := by
  decide +kernel
def t85846 : CertTree := (.advance 8 10 t124754)
theorem t85846_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,0,9,2,8] [] [] t85846 = true := by
  dsimp only [t85846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124754_ok]
  decide +kernel
def t85845 : CertTree := (.advance 8 10 t124753)
theorem t85845_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,9,0,2,8] [] [] t85845 = true := by
  dsimp only [t85845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124753_ok]
  decide +kernel
def t85844 : CertTree := (.advance 8 10 t124752)
theorem t85844_ok : checkTreeNode 11 72 10 [1,5,0,9,4,3,0,0,2,8] [] [] t85844 = true := by
  dsimp only [t85844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124752_ok]
  decide +kernel
def t85843 : CertTree := (.advance 8 10 t124751)
theorem t85843_ok : checkTreeNode 11 72 10 [1,5,9,0,4,3,0,0,2,8] [] [] t85843 = true := by
  dsimp only [t85843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124751_ok]
  decide +kernel
def t85842 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85842_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,0,0,2,8] [9] [] t85842 = true := by
  decide +kernel
def t85841 : CertTree := (.advance 7 9 t124750)
theorem t85841_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,0,8,2,9] [] [] t85841 = true := by
  dsimp only [t85841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124750_ok]
  decide +kernel
def t85840 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t85840_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,9,8,2,0] [] [] t85840 = true := by
  decide +kernel
def t85839 : CertTree := (.dual 10000 [(833,p 0xa94a48a520a92730939439c834618830c2),(834,p 0x54a52439ce),(5000,p 0x5294)] [])
theorem t85839_ok : checkTreeNode 11 72 10 [1,5,0,9,4,3,0,8,2,0] [] [] t85839 = true := by
  decide +kernel
def t85838 : CertTree := (.dual 5001 [(349,p 0xa94a48a520a94730939478c41862083102),(116,p 0x2a529229482649cc1ce51a2106),(2907,p 0x5294)] [])
theorem t85838_ok : checkTreeNode 11 72 10 [1,5,9,0,4,3,0,8,2,0] [] [] t85838 = true := by
  decide +kernel
def t85837 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t85837_ok : checkTreeNode 11 72 10 [1,5,0,0,4,3,0,8,2,0] [9] [] t85837 = true := by
  decide +kernel
def t51513 : CertTree := (.branch false t85877 [(1,t85878),(2,t85879),(4,t85880),(7,t85881)])
theorem t51513_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,4,0,2,6] [] [] t51513 = true := by
  dsimp only [t51513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85877_ok,t85878_ok,t85879_ok,t85880_ok,t85881_ok]
  decide +kernel
def t51512 : CertTree := (.branch false t85872 [(1,t85873),(3,t85874),(4,t85875),(7,t85876)])
theorem t51512_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,4,0,2,6] [] [] t51512 = true := by
  dsimp only [t51512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85872_ok,t85873_ok,t85874_ok,t85875_ok,t85876_ok]
  decide +kernel
def t51511 : CertTree := (.branch false t85867 [(2,t85868),(3,t85869),(4,t85870),(7,t85871)])
theorem t51511_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,4,0,2,8] [] [] t51511 = true := by
  dsimp only [t51511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85867_ok,t85868_ok,t85869_ok,t85870_ok,t85871_ok]
  decide +kernel
def t51510 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t51510_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,4,8,2,0] [] [] t51510 = true := by
  decide +kernel
def t51509 : CertTree := (.branch false t85862 [(2,t85863),(3,t85864),(7,t85865),(9,t85866)])
theorem t51509_ok : checkTreeNode 11 72 9 [1,5,0,0,8,3,4,0,2,0] [] [] t51509 = true := by
  dsimp only [t51509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85862_ok,t85863_ok,t85864_ok,t85865_ok,t85866_ok]
  decide +kernel
def t51508 : CertTree := (.branch false t85857 [(2,t85858),(4,t85859),(7,t85860),(9,t85861)])
theorem t51508_ok : checkTreeNode 11 72 9 [1,5,0,8,0,3,4,0,2,0] [] [] t51508 = true := by
  dsimp only [t51508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85857_ok,t85858_ok,t85859_ok,t85860_ok,t85861_ok]
  decide +kernel
def t51507 : CertTree := (.branch false t85852 [(3,t85853),(4,t85854),(7,t85855),(9,t85856)])
theorem t51507_ok : checkTreeNode 11 72 9 [1,5,8,0,0,3,4,0,2,0] [] [] t51507 = true := by
  dsimp only [t51507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85852_ok,t85853_ok,t85854_ok,t85855_ok,t85856_ok]
  decide +kernel
def t51506 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t51506_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,4,0,2,0] [8] [] t51506 = true := by
  decide +kernel
def t51505 : CertTree := (.branch false t85847 [(1,t85848),(3,t85849),(6,t85850),(7,t85851)])
theorem t51505_ok : checkTreeNode 11 72 9 [1,0,5,0,4,3,0,0,2,6] [] [] t51505 = true := by
  dsimp only [t51505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85847_ok,t85848_ok,t85849_ok,t85850_ok,t85851_ok]
  decide +kernel
def t51504 : CertTree := (.branch false t85842 [(2,t85843),(3,t85844),(6,t85845),(7,t85846)])
theorem t51504_ok : checkTreeNode 11 72 9 [1,5,0,0,4,3,0,0,2,8] [] [] t51504 = true := by
  dsimp only [t51504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85842_ok,t85843_ok,t85844_ok,t85845_ok,t85846_ok]
  decide +kernel
def t51503 : CertTree := (.branch false t85837 [(2,t85838),(3,t85839),(6,t85840),(9,t85841)])
theorem t51503_ok : checkTreeNode 11 72 9 [1,5,0,0,4,3,0,8,2,0] [] [] t51503 = true := by
  dsimp only [t51503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85837_ok,t85838_ok,t85839_ok,t85840_ok,t85841_ok]
  decide +kernel
def t51502 : CertTree := (.dual 9999 [(476,p 0x1529492a520e29061482913c618830c2),(953,p 0x15294912840b1c318818c2),(952,p 0x2a529225081218c6)] [])
theorem t51502_ok : checkTreeNode 11 72 9 [1,5,0,0,4,3,8,0,2,0] [] [] t51502 = true := by
  decide +kernel
def t51501 : CertTree := (.dual 13 [(1,p 0x1529492aa92730939441c834618830c2),(1,p 0x2a52924c739c18c6)] [])
theorem t51501_ok : checkTreeNode 11 72 9 [1,5,0,8,4,3,0,0,2,0] [] [] t51501 = true := by
  decide +kernel
def t51500 : CertTree := (.dual 2 [(1,p 0xa94a4933c73982908)] [])
theorem t51500_ok : checkTreeNode 11 72 9 [1,5,8,0,4,3,0,0,2,0] [] [] t51500 = true := by
  decide +kernel
def t51499 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t51499_ok : checkTreeNode 11 72 9 [1,5,0,0,4,3,0,0,2,0] [8] [] t51499 = true := by
  decide +kernel
def t26413 : CertTree := (.advance 8 10 t51513)
theorem t26413_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,4,0,2,6] [] [] t26413 = true := by
  dsimp only [t26413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51513_ok]
  decide +kernel
def t26412 : CertTree := (.advance 8 10 t51512)
theorem t26412_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,4,0,2,6] [] [] t26412 = true := by
  dsimp only [t26412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51512_ok]
  decide +kernel
def t26411 : CertTree := (.branch false t51506 [(2,t51507),(3,t51508),(4,t51509),(7,t51510),(9,t51511)])
theorem t26411_ok : checkTreeNode 11 72 8 [1,5,0,0,0,3,4,0,2,0] [] [] t26411 = true := by
  dsimp only [t26411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51506_ok,t51507_ok,t51508_ok,t51509_ok,t51510_ok,t51511_ok]
  decide +kernel
def t26410 : CertTree := (.advance 8 10 t51505)
theorem t26410_ok : checkTreeNode 11 72 8 [1,0,5,0,4,3,0,0,2,6] [] [] t26410 = true := by
  dsimp only [t26410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51505_ok]
  decide +kernel
def t26409 : CertTree := (.branch false t51499 [(2,t51500),(3,t51501),(6,t51502),(7,t51503),(9,t51504)])
theorem t26409_ok : checkTreeNode 11 72 8 [1,5,0,0,4,3,0,0,2,0] [] [] t26409 = true := by
  dsimp only [t26409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51499_ok,t51500_ok,t51501_ok,t51502_ok,t51503_ok,t51504_ok]
  decide +kernel
def t10883 : CertTree := (.advance 5 7 t26413)
theorem t10883_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,4,0,2,6] [] [] t10883 = true := by
  dsimp only [t10883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26413_ok]
  decide +kernel
def t10882 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10882_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,4,6,2,0] [] [] t10882 = true := by
  decide +kernel
def t10881 : CertTree := (.dual 10006 [(152,p 0x1529492a520e290612828841079e3882),(909,p 0x54a524a94838a4186922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t10881_ok : checkTreeNode 11 72 7 [1,0,0,5,6,3,4,0,2,0] [] [] t10881 = true := by
  decide +kernel
def t10880 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10880_ok : checkTreeNode 11 72 7 [1,0,6,5,0,3,4,0,2,0] [] [] t10880 = true := by
  decide +kernel
def t10879 : CertTree := (.conflictDup 0 2 5 7)
theorem t10879_ok : checkTreeNode 11 72 7 [1,6,0,5,0,3,4,0,2,0] [] [] t10879 = true := by
  decide +kernel
def t10878 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10878_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,4,0,2,0] [6] [] t10878 = true := by
  decide +kernel
def t10877 : CertTree := (.advance 5 7 t26412)
theorem t10877_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,4,0,2,6] [] [] t10877 = true := by
  dsimp only [t10877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26412_ok]
  decide +kernel
def t10876 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10876_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,4,6,2,0] [] [] t10876 = true := by
  decide +kernel
def t10875 : CertTree := (.dual 9998 [(833,p 0x1529492a520e290614828f1c83162882),(1667,p 0x1529490a1082)] [])
theorem t10875_ok : checkTreeNode 11 72 7 [1,0,5,0,6,3,4,0,2,0] [] [] t10875 = true := by
  decide +kernel
def t10874 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10874_ok : checkTreeNode 11 72 7 [1,0,5,6,0,3,4,0,2,0] [] [] t10874 = true := by
  decide +kernel
def t10873 : CertTree := (.conflictDup 0 2 5 7)
theorem t10873_ok : checkTreeNode 11 72 7 [1,6,5,0,0,3,4,0,2,0] [] [] t10873 = true := by
  decide +kernel
def t10872 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10872_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,4,0,2,0] [6] [] t10872 = true := by
  decide +kernel
def t10871 : CertTree := (.advance 5 7 t26411)
theorem t10871_ok : checkTreeNode 11 72 7 [1,5,0,0,0,3,4,0,2,0] [] [] t10871 = true := by
  dsimp only [t10871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26411_ok]
  decide +kernel
def t10870 : CertTree := (.advance 4 6 t26410)
theorem t10870_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,0,2,6] [] [] t10870 = true := by
  dsimp only [t10870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26410_ok]
  decide +kernel
def t10869 : CertTree := (.dual 9999 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x1529490a1082),(3077,p 0x5294)] [])
theorem t10869_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,6,2,0] [] [] t10869 = true := by
  decide +kernel
def t10868 : CertTree := (.dual 9998 [(833,p 0x1529492a520e290614828f1c83162882),(1667,p 0x1529490a1082)] [])
theorem t10868_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,6,0,2,0] [] [] t10868 = true := by
  decide +kernel
def t10867 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t10867_ok : checkTreeNode 11 72 7 [1,0,5,6,4,3,0,0,2,0] [] [] t10867 = true := by
  decide +kernel
def t10866 : CertTree := (.conflictDup 0 2 4 6)
theorem t10866_ok : checkTreeNode 11 72 7 [1,6,5,0,4,3,0,0,2,0] [] [] t10866 = true := by
  decide +kernel
def t10865 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t10865_ok : checkTreeNode 11 72 7 [1,0,5,0,4,3,0,0,2,0] [6] [] t10865 = true := by
  decide +kernel
def t10864 : CertTree := (.advance 4 6 t26409)
theorem t10864_ok : checkTreeNode 11 72 7 [1,5,0,0,4,3,0,0,2,0] [] [] t10864 = true := by
  dsimp only [t10864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26409_ok]
  decide +kernel
def t3468 : CertTree := (.conflictDup 5 7 8 10)
theorem t3468_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,4,0,2,5] [] [] t3468 = true := by
  decide +kernel
def t3467 : CertTree := (.conflictDup 5 7 7 9)
theorem t3467_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,4,5,2,0] [] [] t3467 = true := by
  decide +kernel
def t3466 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3466_ok : checkTreeNode 11 72 6 [1,0,0,0,5,3,4,0,2,0] [] [] t3466 = true := by
  decide +kernel
def t3465 : CertTree := (.branch false t10878 [(1,t10879),(2,t10880),(4,t10881),(7,t10882),(9,t10883)])
theorem t3465_ok : checkTreeNode 11 72 6 [1,0,0,5,0,3,4,0,2,0] [] [] t3465 = true := by
  dsimp only [t3465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10878_ok,t10879_ok,t10880_ok,t10881_ok,t10882_ok,t10883_ok]
  decide +kernel
def t3464 : CertTree := (.branch false t10872 [(1,t10873),(3,t10874),(4,t10875),(7,t10876),(9,t10877)])
theorem t3464_ok : checkTreeNode 11 72 6 [1,0,5,0,0,3,4,0,2,0] [] [] t3464 = true := by
  dsimp only [t3464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10872_ok,t10873_ok,t10874_ok,t10875_ok,t10876_ok,t10877_ok]
  decide +kernel
def t3463 : CertTree := (.advance 0 2 t10871)
theorem t3463_ok : checkTreeNode 11 72 6 [1,5,0,0,0,3,4,0,2,0] [] [] t3463 = true := by
  dsimp only [t3463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10871_ok]
  decide +kernel
def t3462 : CertTree := (.dual 30 [(1,p 0x54a524a94838a41889e6962882),(2,p 0x54a524a94838841879a5922082),(2,p 0xa94a48a42069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t3462_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,4,0,2,0] [5] [] t3462 = true := by
  decide +kernel
def t3461 : CertTree := (.conflictDup 4 6 8 10)
theorem t3461_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,0,2,5] [] [] t3461 = true := by
  decide +kernel
def t3460 : CertTree := (.conflictDup 4 6 7 9)
theorem t3460_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,5,2,0] [] [] t3460 = true := by
  decide +kernel
def t3459 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3459_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,5,0,2,0] [] [] t3459 = true := by
  decide +kernel
def t3458 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t3458_ok : checkTreeNode 11 72 6 [1,0,0,5,4,3,0,0,2,0] [] [] t3458 = true := by
  decide +kernel
def t3457 : CertTree := (.branch false t10865 [(1,t10866),(3,t10867),(6,t10868),(7,t10869),(9,t10870)])
theorem t3457_ok : checkTreeNode 11 72 6 [1,0,5,0,4,3,0,0,2,0] [] [] t3457 = true := by
  dsimp only [t3457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10865_ok,t10866_ok,t10867_ok,t10868_ok,t10869_ok,t10870_ok]
  decide +kernel
def t3456 : CertTree := (.advance 0 2 t10864)
theorem t3456_ok : checkTreeNode 11 72 6 [1,5,0,0,4,3,0,0,2,0] [] [] t3456 = true := by
  dsimp only [t3456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10864_ok]
  decide +kernel
def t3455 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t3455_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,0,2,0] [5] [] t3455 = true := by
  decide +kernel
def t763 : CertTree := (.branch false t3462 [(1,t3463),(2,t3464),(3,t3465),(4,t3466),(7,t3467),(9,t3468)])
theorem t763_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,4,0,2,0] [] [] t763 = true := by
  dsimp only [t763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3462_ok,t3463_ok,t3464_ok,t3465_ok,t3466_ok,t3467_ok,t3468_ok]
  decide +kernel
def t762 : CertTree := (.branch false t3455 [(1,t3456),(2,t3457),(3,t3458),(6,t3459),(7,t3460),(9,t3461)])
theorem t762_ok : checkTreeNode 11 72 5 [1,0,0,0,4,3,0,0,2,0] [] [] t762 = true := by
  dsimp only [t762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3455_ok,t3456_ok,t3457_ok,t3458_ok,t3459_ok,t3460_ok,t3461_ok]
  decide +kernel
end Pure11L72
