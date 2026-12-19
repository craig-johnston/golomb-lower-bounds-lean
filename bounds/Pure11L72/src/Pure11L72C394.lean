import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t183645 : CertTree := (.conflictDup 5 7 8 10)
theorem t183645_ok : checkTreeNode 11 72 13 [1,2,7,0,8,5,12,4,11,6] [] [] t183645 = true := by
  decide +kernel
def t183644 : CertTree := (.conflictDup 1 4 7 10)
theorem t183644_ok : checkTreeNode 11 72 13 [1,2,7,12,8,5,0,4,11,6] [] [] t183644 = true := by
  decide +kernel
def t183643 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t183643_ok : checkTreeNode 11 72 13 [1,2,7,0,8,5,0,4,11,6] [12] [] t183643 = true := by
  decide +kernel
def t183642 : CertTree := (.conflictDup 5 7 7 9)
theorem t183642_ok : checkTreeNode 11 72 13 [1,2,7,0,8,5,11,4,12,6] [] [] t183642 = true := by
  decide +kernel
def t183641 : CertTree := (.conflictDup 3 5 5 8)
theorem t183641_ok : checkTreeNode 11 72 13 [1,2,7,12,8,5,11,4,0,6] [] [] t183641 = true := by
  decide +kernel
def t183640 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183640_ok : checkTreeNode 11 72 13 [1,2,7,0,8,5,11,4,0,6] [12] [] t183640 = true := by
  decide +kernel
def t183639 : CertTree := (.conflictDup 2 4 8 10)
theorem t183639_ok : checkTreeNode 11 72 13 [1,2,7,11,8,5,0,4,12,6] [] [] t183639 = true := by
  decide +kernel
def t183638 : CertTree := (.conflictDup 0 4 5 8)
theorem t183638_ok : checkTreeNode 11 72 13 [1,2,7,11,8,5,12,4,0,6] [] [] t183638 = true := by
  decide +kernel
def t183637 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t183637_ok : checkTreeNode 11 72 13 [1,2,7,11,8,5,0,4,0,6] [12] [] t183637 = true := by
  decide +kernel
def t151313 : CertTree := (.branch false t183643 [(3,t183644),(6,t183645)])
theorem t151313_ok : checkTreeNode 11 72 12 [1,2,7,0,8,5,0,4,11,6] [] [] t151313 = true := by
  dsimp only [t151313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183643_ok,t183644_ok,t183645_ok]
  decide +kernel
def t151312 : CertTree := (.branch false t183640 [(3,t183641),(8,t183642)])
theorem t151312_ok : checkTreeNode 11 72 12 [1,2,7,0,8,5,11,4,0,6] [] [] t151312 = true := by
  dsimp only [t151312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183640_ok,t183641_ok,t183642_ok]
  decide +kernel
def t151311 : CertTree := (.branch false t183637 [(6,t183638),(8,t183639)])
theorem t151311_ok : checkTreeNode 11 72 12 [1,2,7,11,8,5,0,4,0,6] [] [] t151311 = true := by
  dsimp only [t151311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183637_ok,t183638_ok,t183639_ok]
  decide +kernel
def t151310 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t151310_ok : checkTreeNode 11 72 12 [1,2,7,0,8,5,0,4,0,6] [11] [] t151310 = true := by
  decide +kernel
def t151309 : CertTree := (.conflictDup 3 6 6 9)
theorem t151309_ok : checkTreeNode 11 72 12 [1,2,0,9,7,5,11,4,6,8] [] [] t151309 = true := by
  decide +kernel
def t151308 : CertTree := (.conflictDup 0 3 8 10)
theorem t151308_ok : checkTreeNode 11 72 12 [1,2,11,9,7,5,0,4,6,8] [] [] t151308 = true := by
  decide +kernel
def t151307 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151307_ok : checkTreeNode 11 72 12 [1,2,0,9,7,5,0,4,6,8] [11] [] t151307 = true := by
  decide +kernel
def t151306 : CertTree := (.conflictDup 4 6 7 9)
theorem t151306_ok : checkTreeNode 11 72 12 [1,2,6,0,10,5,0,4,11,7] [] [] t151306 = true := by
  decide +kernel
def t151305 : CertTree := (.conflictDup 4 6 6 8)
theorem t151305_ok : checkTreeNode 11 72 12 [1,2,6,0,10,5,11,4,0,7] [] [] t151305 = true := by
  decide +kernel
def t151304 : CertTree := (.dual 4 [(1,p 0x1525282241cc)] [])
theorem t151304_ok : checkTreeNode 11 72 12 [1,2,6,11,10,5,0,4,0,7] [] [] t151304 = true := by
  decide +kernel
def t151303 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t151303_ok : checkTreeNode 11 72 12 [1,2,6,0,10,5,0,4,0,7] [11] [] t151303 = true := by
  decide +kernel
def t112841 : CertTree := (.conflictDup 5 8 8 10)
theorem t112841_ok : checkTreeNode 11 72 11 [1,2,0,9,8,5,7,4,10,6] [] [] t112841 = true := by
  decide +kernel
def t112840 : CertTree := (.conflictDup 1 3 5 7)
theorem t112840_ok : checkTreeNode 11 72 11 [1,2,10,9,8,5,7,4,0,6] [] [] t112840 = true := by
  decide +kernel
def t112839 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112839_ok : checkTreeNode 11 72 11 [1,2,0,9,8,5,7,4,0,6] [10] [] t112839 = true := by
  decide +kernel
def t112838 : CertTree := (.conflictDup 5 8 8 10)
theorem t112838_ok : checkTreeNode 11 72 11 [1,2,0,8,9,5,7,4,10,6] [] [] t112838 = true := by
  decide +kernel
def t112837 : CertTree := (.conflictDup 1 3 5 7)
theorem t112837_ok : checkTreeNode 11 72 11 [1,2,10,8,9,5,7,4,0,6] [] [] t112837 = true := by
  decide +kernel
def t112836 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112836_ok : checkTreeNode 11 72 11 [1,2,0,8,9,5,7,4,0,6] [10] [] t112836 = true := by
  decide +kernel
def t112835 : CertTree := (.conflictDup 3 6 7 10)
theorem t112835_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,9,4,10,6] [] [] t112835 = true := by
  decide +kernel
def t112834 : CertTree := (.conflictDup 0 3 6 8)
theorem t112834_ok : checkTreeNode 11 72 11 [1,2,10,8,7,5,9,4,0,6] [] [] t112834 = true := by
  decide +kernel
def t112833 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112833_ok : checkTreeNode 11 72 11 [1,2,0,8,7,5,9,4,0,6] [10] [] t112833 = true := by
  decide +kernel
def t112832 : CertTree := (.conflictDup 3 5 8 10)
theorem t112832_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,8,4,10,6] [] [] t112832 = true := by
  decide +kernel
def t112831 : CertTree := (.conflictDup 1 3 6 8)
theorem t112831_ok : checkTreeNode 11 72 11 [1,2,10,7,9,5,8,4,0,6] [] [] t112831 = true := by
  decide +kernel
def t112830 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112830_ok : checkTreeNode 11 72 11 [1,2,0,7,9,5,8,4,0,6] [10] [] t112830 = true := by
  decide +kernel
def t112829 : CertTree := (.branch false t151310 [(3,t151311),(6,t151312),(8,t151313)])
theorem t112829_ok : checkTreeNode 11 72 11 [1,2,7,0,8,5,0,4,0,6] [] [] t112829 = true := by
  dsimp only [t112829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151310_ok,t151311_ok,t151312_ok,t151313_ok]
  decide +kernel
def t112828 : CertTree := (.branch false t151307 [(2,t151308),(6,t151309)])
theorem t112828_ok : checkTreeNode 11 72 11 [1,2,0,9,7,5,0,4,6,8] [] [] t112828 = true := by
  dsimp only [t112828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151307_ok,t151308_ok,t151309_ok]
  decide +kernel
def t112827 : CertTree := (.conflictDup 3 5 6 8)
theorem t112827_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,10,4,9,7] [] [] t112827 = true := by
  decide +kernel
def t112826 : CertTree := (.conflictDup 1 4 7 10)
theorem t112826_ok : checkTreeNode 11 72 11 [1,2,10,8,6,5,0,4,9,7] [] [] t112826 = true := by
  decide +kernel
def t112825 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112825_ok : checkTreeNode 11 72 11 [1,2,0,8,6,5,0,4,9,7] [10] [] t112825 = true := by
  decide +kernel
def t112824 : CertTree := (.conflictDup 4 6 8 10)
theorem t112824_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,9,4,8,7] [] [] t112824 = true := by
  decide +kernel
def t112823 : CertTree := (.conflictDup 0 4 7 10)
theorem t112823_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,9,4,8,7] [] [] t112823 = true := by
  decide +kernel
def t112822 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112822_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,9,4,8,7] [10] [] t112822 = true := by
  decide +kernel
def t112821 : CertTree := (.conflictDup 3 5 6 8)
theorem t112821_ok : checkTreeNode 11 72 11 [1,2,0,6,8,5,10,4,7,9] [] [] t112821 = true := by
  decide +kernel
def t112820 : CertTree := (.conflictDup 2 4 8 10)
theorem t112820_ok : checkTreeNode 11 72 11 [1,2,10,6,8,5,0,4,7,9] [] [] t112820 = true := by
  decide +kernel
def t112819 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112819_ok : checkTreeNode 11 72 11 [1,2,0,6,8,5,0,4,7,9] [10] [] t112819 = true := by
  decide +kernel
def t112818 : CertTree := (.dual 4 [(1,p 0x1120e61a48841842082102)] [])
theorem t112818_ok : checkTreeNode 11 72 11 [1,2,6,0,0,5,0,4,10,7] [] [] t112818 = true := by
  decide +kernel
def t112817 : CertTree := (.dual 5 [(1,p 0x1525281a48841842082102),(1,p 0x1325281a2108)] [])
theorem t112817_ok : checkTreeNode 11 72 11 [1,2,6,0,0,5,10,4,0,7] [] [] t112817 = true := by
  decide +kernel
def t112816 : CertTree := (.branch false t151303 [(3,t151304),(6,t151305),(8,t151306)])
theorem t112816_ok : checkTreeNode 11 72 11 [1,2,6,0,10,5,0,4,0,7] [] [] t112816 = true := by
  dsimp only [t112816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151303_ok,t151304_ok,t151305_ok,t151306_ok]
  decide +kernel
def t112815 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t112815_ok : checkTreeNode 11 72 11 [1,2,6,10,0,5,0,4,0,7] [] [] t112815 = true := by
  decide +kernel
def t112814 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t112814_ok : checkTreeNode 11 72 11 [1,2,6,0,0,5,0,4,0,7] [10] [] t112814 = true := by
  decide +kernel
def t73812 : CertTree := (.conflictDup 6 8 8 10)
theorem t73812_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,9,4,7,6] [] [] t73812 = true := by
  decide +kernel
def t73811 : CertTree := (.conflictDup 3 5 7 10)
theorem t73811_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,0,4,7,6] [] [] t73811 = true := by
  decide +kernel
def t73810 : CertTree := (.conflictDup 2 4 7 10)
theorem t73810_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,0,4,7,6] [] [] t73810 = true := by
  decide +kernel
def t73809 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73809_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,0,4,7,6] [9] [] t73809 = true := by
  decide +kernel
def t73808 : CertTree := (.conflictDup 4 6 7 9)
theorem t73808_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,7,4,9,6] [] [] t73808 = true := by
  decide +kernel
def t73807 : CertTree := (.branch false t112839 [(2,t112840),(8,t112841)])
theorem t73807_ok : checkTreeNode 11 72 10 [1,2,0,9,8,5,7,4,0,6] [] [] t73807 = true := by
  dsimp only [t73807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112839_ok,t112840_ok,t112841_ok]
  decide +kernel
def t73806 : CertTree := (.conflictDup 1 3 6 8)
theorem t73806_ok : checkTreeNode 11 72 10 [1,2,9,0,8,5,7,4,0,6] [] [] t73806 = true := by
  decide +kernel
def t73805 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73805_ok : checkTreeNode 11 72 10 [1,2,0,0,8,5,7,4,0,6] [9] [] t73805 = true := by
  decide +kernel
def t73804 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t73804_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,7,4,9,6] [] [] t73804 = true := by
  decide +kernel
def t73803 : CertTree := (.branch false t112836 [(2,t112837),(8,t112838)])
theorem t73803_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,7,4,0,6] [] [] t73803 = true := by
  dsimp only [t73803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112836_ok,t112837_ok,t112838_ok]
  decide +kernel
def t73802 : CertTree := (.conflictDup 1 3 6 8)
theorem t73802_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,7,4,0,6] [] [] t73802 = true := by
  decide +kernel
def t73801 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73801_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,7,4,0,6] [9] [] t73801 = true := by
  decide +kernel
def t73800 : CertTree := (.conflictDup 3 5 8 10)
theorem t73800_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,4,9,6] [] [] t73800 = true := by
  decide +kernel
def t73799 : CertTree := (.branch false t112833 [(2,t112834),(8,t112835)])
theorem t73799_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,9,4,0,6] [] [] t73799 = true := by
  dsimp only [t73799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112833_ok,t112834_ok,t112835_ok]
  decide +kernel
def t73798 : CertTree := (.conflictDup 0 3 4 6)
theorem t73798_ok : checkTreeNode 11 72 10 [1,2,9,8,7,5,0,4,0,6] [] [] t73798 = true := by
  decide +kernel
def t73797 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73797_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,4,0,6] [9] [] t73797 = true := by
  decide +kernel
def t73796 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t73796_ok : checkTreeNode 11 72 10 [1,2,8,0,7,5,0,4,9,6] [] [] t73796 = true := by
  decide +kernel
def t73795 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t73795_ok : checkTreeNode 11 72 10 [1,2,8,0,7,5,9,4,0,6] [] [] t73795 = true := by
  decide +kernel
def t73794 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t73794_ok : checkTreeNode 11 72 10 [1,2,8,9,7,5,0,4,0,6] [] [] t73794 = true := by
  decide +kernel
def t73793 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t73793_ok : checkTreeNode 11 72 10 [1,2,8,0,7,5,0,4,0,6] [9] [] t73793 = true := by
  decide +kernel
def t73792 : CertTree := (.conflictDup 5 7 8 10)
theorem t73792_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,9,4,8,6] [] [] t73792 = true := by
  decide +kernel
def t73791 : CertTree := (.conflictDup 4 6 8 10)
theorem t73791_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,0,4,8,6] [] [] t73791 = true := by
  decide +kernel
def t73790 : CertTree := (.conflictDup 1 4 7 10)
theorem t73790_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,0,4,8,6] [] [] t73790 = true := by
  decide +kernel
def t73789 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73789_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,0,4,8,6] [9] [] t73789 = true := by
  decide +kernel
def t73788 : CertTree := (.conflictDup 5 7 7 9)
theorem t73788_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,8,4,9,6] [] [] t73788 = true := by
  decide +kernel
def t73787 : CertTree := (.branch false t112830 [(2,t112831),(8,t112832)])
theorem t73787_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,8,4,0,6] [] [] t73787 = true := by
  dsimp only [t73787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112830_ok,t112831_ok,t112832_ok]
  decide +kernel
def t73786 : CertTree := (.conflictDup 0 3 6 8)
theorem t73786_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,8,4,0,6] [] [] t73786 = true := by
  decide +kernel
def t73785 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73785_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,8,4,0,6] [9] [] t73785 = true := by
  decide +kernel
def t73784 : CertTree := (.conflictDup 3 5 8 10)
theorem t73784_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,4,9,6] [] [] t73784 = true := by
  decide +kernel
def t73783 : CertTree := (.conflictDup 4 6 6 8)
theorem t73783_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,9,4,0,6] [] [] t73783 = true := by
  decide +kernel
def t73782 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t73782_ok : checkTreeNode 11 72 10 [1,2,9,7,8,5,0,4,0,6] [] [] t73782 = true := by
  decide +kernel
def t73781 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73781_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,4,0,6] [9] [] t73781 = true := by
  decide +kernel
def t73780 : CertTree := (.advance 0 3 t112829)
theorem t73780_ok : checkTreeNode 11 72 10 [1,2,7,0,8,5,0,4,0,6] [] [] t73780 = true := by
  dsimp only [t73780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112829_ok]
  decide +kernel
def t73779 : CertTree := (.conflictDup 6 8 8 10)
theorem t73779_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,9,4,6,7] [] [] t73779 = true := by
  decide +kernel
def t73778 : CertTree := (.conflictDup 3 5 7 10)
theorem t73778_ok : checkTreeNode 11 72 10 [1,2,0,8,9,5,0,4,6,7] [] [] t73778 = true := by
  decide +kernel
def t73777 : CertTree := (.conflictDup 2 4 7 10)
theorem t73777_ok : checkTreeNode 11 72 10 [1,2,9,8,0,5,0,4,6,7] [] [] t73777 = true := by
  decide +kernel
def t73776 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73776_ok : checkTreeNode 11 72 10 [1,2,0,8,0,5,0,4,6,7] [9] [] t73776 = true := by
  decide +kernel
def t73775 : CertTree := (.conflictDup 5 7 8 10)
theorem t73775_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,9,4,6,8] [] [] t73775 = true := by
  decide +kernel
def t73774 : CertTree := (.advance 7 9 t112828)
theorem t73774_ok : checkTreeNode 11 72 10 [1,2,0,9,7,5,0,4,6,8] [] [] t73774 = true := by
  dsimp only [t73774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112828_ok]
  decide +kernel
def t73773 : CertTree := (.conflictDup 0 3 4 6)
theorem t73773_ok : checkTreeNode 11 72 10 [1,2,9,0,7,5,0,4,6,8] [] [] t73773 = true := by
  decide +kernel
def t73772 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t73772_ok : checkTreeNode 11 72 10 [1,2,0,0,7,5,0,4,6,8] [9] [] t73772 = true := by
  decide +kernel
def t73771 : CertTree := (.conflictDup 3 5 8 10)
theorem t73771_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,4,6,9] [] [] t73771 = true := by
  decide +kernel
def t73770 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73770_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,9,4,6,0] [] [] t73770 = true := by
  decide +kernel
def t73769 : CertTree := (.conflictDup 0 3 4 6)
theorem t73769_ok : checkTreeNode 11 72 10 [1,2,9,8,7,5,0,4,6,0] [] [] t73769 = true := by
  decide +kernel
def t73768 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73768_ok : checkTreeNode 11 72 10 [1,2,0,8,7,5,0,4,6,0] [9] [] t73768 = true := by
  decide +kernel
def t73767 : CertTree := (.conflictDup 5 7 8 10)
theorem t73767_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,9,4,6,8] [] [] t73767 = true := by
  decide +kernel
def t73766 : CertTree := (.conflictDup 4 6 8 10)
theorem t73766_ok : checkTreeNode 11 72 10 [1,2,0,7,9,5,0,4,6,8] [] [] t73766 = true := by
  decide +kernel
def t73765 : CertTree := (.conflictDup 1 4 7 10)
theorem t73765_ok : checkTreeNode 11 72 10 [1,2,9,7,0,5,0,4,6,8] [] [] t73765 = true := by
  decide +kernel
def t73764 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73764_ok : checkTreeNode 11 72 10 [1,2,0,7,0,5,0,4,6,8] [9] [] t73764 = true := by
  decide +kernel
def t73763 : CertTree := (.conflictDup 3 5 8 10)
theorem t73763_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,4,6,9] [] [] t73763 = true := by
  decide +kernel
def t73762 : CertTree := (.conflictDup 4 6 6 8)
theorem t73762_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,9,4,6,0] [] [] t73762 = true := by
  decide +kernel
def t73761 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73761_ok : checkTreeNode 11 72 10 [1,2,9,7,8,5,0,4,6,0] [] [] t73761 = true := by
  decide +kernel
def t73760 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73760_ok : checkTreeNode 11 72 10 [1,2,0,7,8,5,0,4,6,0] [9] [] t73760 = true := by
  decide +kernel
def t73759 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t73759_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,9,4,8,7] [] [] t73759 = true := by
  decide +kernel
def t73758 : CertTree := (.conflictDup 3 5 8 10)
theorem t73758_ok : checkTreeNode 11 72 10 [1,2,0,9,6,5,0,4,8,7] [] [] t73758 = true := by
  decide +kernel
def t73757 : CertTree := (.conflictDup 0 3 7 9)
theorem t73757_ok : checkTreeNode 11 72 10 [1,2,9,0,6,5,0,4,8,7] [] [] t73757 = true := by
  decide +kernel
def t73756 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t73756_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,0,4,8,7] [9] [] t73756 = true := by
  decide +kernel
def t73755 : CertTree := (.conflictDup 5 7 7 9)
theorem t73755_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,8,4,9,7] [] [] t73755 = true := by
  decide +kernel
def t73754 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t73754_ok : checkTreeNode 11 72 10 [1,2,0,9,6,5,8,4,0,7] [] [] t73754 = true := by
  decide +kernel
def t73753 : CertTree := (.conflictDup 0 3 6 8)
theorem t73753_ok : checkTreeNode 11 72 10 [1,2,9,0,6,5,8,4,0,7] [] [] t73753 = true := by
  decide +kernel
def t73752 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73752_ok : checkTreeNode 11 72 10 [1,2,0,0,6,5,8,4,0,7] [9] [] t73752 = true := by
  decide +kernel
def t73751 : CertTree := (.branch false t112825 [(2,t112826),(6,t112827)])
theorem t73751_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,0,4,9,7] [] [] t73751 = true := by
  dsimp only [t73751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112825_ok,t112826_ok,t112827_ok]
  decide +kernel
def t73750 : CertTree := (.conflictDup 3 5 5 7)
theorem t73750_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,9,4,0,7] [] [] t73750 = true := by
  decide +kernel
def t73749 : CertTree := (.conflictDup 1 3 4 6)
theorem t73749_ok : checkTreeNode 11 72 10 [1,2,9,8,6,5,0,4,0,7] [] [] t73749 = true := by
  decide +kernel
def t73748 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73748_ok : checkTreeNode 11 72 10 [1,2,0,8,6,5,0,4,0,7] [9] [] t73748 = true := by
  decide +kernel
def t73747 : CertTree := (.conflictDup 3 5 7 9)
theorem t73747_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,4,9,8] [] [] t73747 = true := by
  decide +kernel
def t73746 : CertTree := (.conflictDup 3 5 6 8)
theorem t73746_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,9,4,0,8] [] [] t73746 = true := by
  decide +kernel
def t73745 : CertTree := (.conflictDup 1 3 4 6)
theorem t73745_ok : checkTreeNode 11 72 10 [1,2,9,7,6,5,0,4,0,8] [] [] t73745 = true := by
  decide +kernel
def t73744 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73744_ok : checkTreeNode 11 72 10 [1,2,0,7,6,5,0,4,0,8] [9] [] t73744 = true := by
  decide +kernel
def t73743 : CertTree := (.branch false t112822 [(2,t112823),(4,t112824)])
theorem t73743_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,9,4,8,7] [] [] t73743 = true := by
  dsimp only [t73743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112822_ok,t112823_ok,t112824_ok]
  decide +kernel
def t73742 : CertTree := (.conflictDup 3 5 8 10)
theorem t73742_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,0,4,8,7] [] [] t73742 = true := by
  decide +kernel
def t73741 : CertTree := (.conflictDup 2 4 8 10)
theorem t73741_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,0,4,8,7] [] [] t73741 = true := by
  decide +kernel
def t73740 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73740_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,0,4,8,7] [9] [] t73740 = true := by
  decide +kernel
def t73739 : CertTree := (.conflictDup 5 7 7 9)
theorem t73739_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,8,4,9,7] [] [] t73739 = true := by
  decide +kernel
def t73738 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t73738_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,8,4,0,7] [] [] t73738 = true := by
  decide +kernel
def t73737 : CertTree := (.conflictDup 0 3 6 8)
theorem t73737_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,8,4,0,7] [] [] t73737 = true := by
  decide +kernel
def t73736 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73736_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,8,4,0,7] [9] [] t73736 = true := by
  decide +kernel
def t73735 : CertTree := (.conflictDup 4 6 7 9)
theorem t73735_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,4,9,7] [] [] t73735 = true := by
  decide +kernel
def t73734 : CertTree := (.conflictDup 4 6 6 8)
theorem t73734_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,9,4,0,7] [] [] t73734 = true := by
  decide +kernel
def t73733 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t73733_ok : checkTreeNode 11 72 10 [1,2,9,6,8,5,0,4,0,7] [] [] t73733 = true := by
  decide +kernel
def t73732 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73732_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,4,0,7] [9] [] t73732 = true := by
  decide +kernel
def t73731 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t73731_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,9,4,7,8] [] [] t73731 = true := by
  decide +kernel
def t73730 : CertTree := (.conflictDup 3 5 8 10)
theorem t73730_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,0,4,7,8] [] [] t73730 = true := by
  decide +kernel
def t73729 : CertTree := (.conflictDup 2 4 8 10)
theorem t73729_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,0,4,7,8] [] [] t73729 = true := by
  decide +kernel
def t73728 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73728_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,0,4,7,8] [9] [] t73728 = true := by
  decide +kernel
def t73727 : CertTree := (.branch false t112819 [(2,t112820),(6,t112821)])
theorem t73727_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,4,7,9] [] [] t73727 = true := by
  dsimp only [t73727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112819_ok,t112820_ok,t112821_ok]
  decide +kernel
def t73726 : CertTree := (.conflictDup 4 6 6 8)
theorem t73726_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,9,4,7,0] [] [] t73726 = true := by
  decide +kernel
def t73725 : CertTree := (.conflictDup 1 3 7 9)
theorem t73725_ok : checkTreeNode 11 72 10 [1,2,9,6,8,5,0,4,7,0] [] [] t73725 = true := by
  decide +kernel
def t73724 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73724_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,4,7,0] [9] [] t73724 = true := by
  decide +kernel
def t73723 : CertTree := (.conflictDup 3 5 7 9)
theorem t73723_ok : checkTreeNode 11 72 10 [1,2,0,6,7,5,0,4,9,8] [] [] t73723 = true := by
  decide +kernel
def t73722 : CertTree := (.conflictDup 3 5 6 8)
theorem t73722_ok : checkTreeNode 11 72 10 [1,2,0,6,7,5,9,4,0,8] [] [] t73722 = true := by
  decide +kernel
def t73721 : CertTree := (.conflictDup 0 3 4 6)
theorem t73721_ok : checkTreeNode 11 72 10 [1,2,9,6,7,5,0,4,0,8] [] [] t73721 = true := by
  decide +kernel
def t73720 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73720_ok : checkTreeNode 11 72 10 [1,2,0,6,7,5,0,4,0,8] [9] [] t73720 = true := by
  decide +kernel
def t73719 : CertTree := (.branch false t112814 [(3,t112815),(4,t112816),(6,t112817),(8,t112818)])
theorem t73719_ok : checkTreeNode 11 72 10 [1,2,6,0,0,5,0,4,0,7] [] [] t73719 = true := by
  dsimp only [t73719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112814_ok,t112815_ok,t112816_ok,t112817_ok,t112818_ok]
  decide +kernel
def t41271 : CertTree := (.conflictDup 5 7 8 10)
theorem t41271_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,8,4,7,6] [] [] t41271 = true := by
  decide +kernel
def t41270 : CertTree := (.conflictDup 4 6 8 10)
theorem t41270_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,0,4,7,6] [] [] t41270 = true := by
  decide +kernel
def t41269 : CertTree := (.branch false t73809 [(2,t73810),(4,t73811),(6,t73812)])
theorem t41269_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,0,4,7,6] [] [] t41269 = true := by
  dsimp only [t41269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73809_ok,t73810_ok,t73811_ok,t73812_ok]
  decide +kernel
def t41268 : CertTree := (.conflictDup 0 3 7 9)
theorem t41268_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,0,4,7,6] [] [] t41268 = true := by
  decide +kernel
def t41267 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41267_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,0,4,7,6] [8] [] t41267 = true := by
  decide +kernel
def t41266 : CertTree := (.conflictDup 5 7 7 9)
theorem t41266_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,7,4,8,6] [] [] t41266 = true := by
  decide +kernel
def t41265 : CertTree := (.branch false t73805 [(2,t73806),(3,t73807),(8,t73808)])
theorem t41265_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,7,4,0,6] [] [] t41265 = true := by
  dsimp only [t41265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73805_ok,t73806_ok,t73807_ok,t73808_ok]
  decide +kernel
def t41264 : CertTree := (.branch false t73801 [(2,t73802),(4,t73803),(8,t73804)])
theorem t41264_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,7,4,0,6] [] [] t41264 = true := by
  dsimp only [t41264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73801_ok,t73802_ok,t73803_ok,t73804_ok]
  decide +kernel
def t41263 : CertTree := (.conflictDup 0 3 6 8)
theorem t41263_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,7,4,0,6] [] [] t41263 = true := by
  decide +kernel
def t41262 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t41262_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,7,4,0,6] [8] [] t41262 = true := by
  decide +kernel
def t41261 : CertTree := (.conflictDup 4 6 7 9)
theorem t41261_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,4,8,6] [] [] t41261 = true := by
  decide +kernel
def t41260 : CertTree := (.conflictDup 4 6 6 8)
theorem t41260_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,8,4,0,6] [] [] t41260 = true := by
  decide +kernel
def t41259 : CertTree := (.branch false t73797 [(2,t73798),(6,t73799),(8,t73800)])
theorem t41259_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,0,4,0,6] [] [] t41259 = true := by
  dsimp only [t41259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73797_ok,t73798_ok,t73799_ok,t73800_ok]
  decide +kernel
def t41258 : CertTree := (.branch false t73793 [(3,t73794),(6,t73795),(8,t73796)])
theorem t41258_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,0,4,0,6] [] [] t41258 = true := by
  dsimp only [t41258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73793_ok,t73794_ok,t73795_ok,t73796_ok]
  decide +kernel
def t41257 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t41257_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,4,0,6] [8] [] t41257 = true := by
  decide +kernel
def t41256 : CertTree := (.branch false t73789 [(2,t73790),(4,t73791),(6,t73792)])
theorem t41256_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,4,8,6] [] [] t41256 = true := by
  dsimp only [t41256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73789_ok,t73790_ok,t73791_ok,t73792_ok]
  decide +kernel
def t41255 : CertTree := (.branch false t73785 [(2,t73786),(4,t73787),(8,t73788)])
theorem t41255_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,8,4,0,6] [] [] t41255 = true := by
  dsimp only [t41255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73785_ok,t73786_ok,t73787_ok,t73788_ok]
  decide +kernel
def t41254 : CertTree := (.branch false t73781 [(2,t73782),(6,t73783),(8,t73784)])
theorem t41254_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,0,4,0,6] [] [] t41254 = true := by
  dsimp only [t41254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73781_ok,t73782_ok,t73783_ok,t73784_ok]
  decide +kernel
def t41253 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t41253_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,0,4,0,6] [] [] t41253 = true := by
  decide +kernel
def t41252 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t41252_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,4,0,6] [8] [] t41252 = true := by
  decide +kernel
def t41251 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t41251_ok : checkTreeNode 11 72 9 [1,2,7,0,0,5,0,4,8,6] [] [] t41251 = true := by
  decide +kernel
def t41250 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t41250_ok : checkTreeNode 11 72 9 [1,2,7,0,0,5,8,4,0,6] [] [] t41250 = true := by
  decide +kernel
def t41249 : CertTree := (.advance 1 3 t73780)
theorem t41249_ok : checkTreeNode 11 72 9 [1,2,7,0,8,5,0,4,0,6] [] [] t41249 = true := by
  dsimp only [t41249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73780_ok]
  decide +kernel
def t41248 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t41248_ok : checkTreeNode 11 72 9 [1,2,7,8,0,5,0,4,0,6] [] [] t41248 = true := by
  decide +kernel
def t41247 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t41247_ok : checkTreeNode 11 72 9 [1,2,7,0,0,5,0,4,0,6] [8] [] t41247 = true := by
  decide +kernel
def t41246 : CertTree := (.conflictDup 5 7 8 10)
theorem t41246_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,8,4,6,7] [] [] t41246 = true := by
  decide +kernel
def t41245 : CertTree := (.conflictDup 4 6 8 10)
theorem t41245_ok : checkTreeNode 11 72 9 [1,2,0,0,8,5,0,4,6,7] [] [] t41245 = true := by
  decide +kernel
def t41244 : CertTree := (.branch false t73776 [(2,t73777),(4,t73778),(6,t73779)])
theorem t41244_ok : checkTreeNode 11 72 9 [1,2,0,8,0,5,0,4,6,7] [] [] t41244 = true := by
  dsimp only [t41244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73776_ok,t73777_ok,t73778_ok,t73779_ok]
  decide +kernel
def t41243 : CertTree := (.conflictDup 1 3 7 9)
theorem t41243_ok : checkTreeNode 11 72 9 [1,2,8,0,0,5,0,4,6,7] [] [] t41243 = true := by
  decide +kernel
def t41242 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41242_ok : checkTreeNode 11 72 9 [1,2,0,0,0,5,0,4,6,7] [8] [] t41242 = true := by
  decide +kernel
def t41241 : CertTree := (.branch false t73772 [(2,t73773),(3,t73774),(6,t73775)])
theorem t41241_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,4,6,8] [] [] t41241 = true := by
  dsimp only [t41241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73772_ok,t73773_ok,t73774_ok,t73775_ok]
  decide +kernel
def t41240 : CertTree := (.conflictDup 4 6 6 8)
theorem t41240_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,8,4,6,0] [] [] t41240 = true := by
  decide +kernel
def t41239 : CertTree := (.branch false t73768 [(2,t73769),(6,t73770),(9,t73771)])
theorem t41239_ok : checkTreeNode 11 72 9 [1,2,0,8,7,5,0,4,6,0] [] [] t41239 = true := by
  dsimp only [t41239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73768_ok,t73769_ok,t73770_ok,t73771_ok]
  decide +kernel
def t41238 : CertTree := (.conflictDup 1 3 7 9)
theorem t41238_ok : checkTreeNode 11 72 9 [1,2,8,0,7,5,0,4,6,0] [] [] t41238 = true := by
  decide +kernel
def t41237 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t41237_ok : checkTreeNode 11 72 9 [1,2,0,0,7,5,0,4,6,0] [8] [] t41237 = true := by
  decide +kernel
def t41236 : CertTree := (.branch false t73764 [(2,t73765),(4,t73766),(6,t73767)])
theorem t41236_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,4,6,8] [] [] t41236 = true := by
  dsimp only [t41236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73764_ok,t73765_ok,t73766_ok,t73767_ok]
  decide +kernel
def t41235 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41235_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,8,4,6,0] [] [] t41235 = true := by
  decide +kernel
def t41234 : CertTree := (.branch false t73760 [(2,t73761),(6,t73762),(9,t73763)])
theorem t41234_ok : checkTreeNode 11 72 9 [1,2,0,7,8,5,0,4,6,0] [] [] t41234 = true := by
  dsimp only [t41234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73760_ok,t73761_ok,t73762_ok,t73763_ok]
  decide +kernel
def t41233 : CertTree := (.conflictDup 1 3 7 9)
theorem t41233_ok : checkTreeNode 11 72 9 [1,2,8,7,0,5,0,4,6,0] [] [] t41233 = true := by
  decide +kernel
def t41232 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41232_ok : checkTreeNode 11 72 9 [1,2,0,7,0,5,0,4,6,0] [8] [] t41232 = true := by
  decide +kernel
def t41231 : CertTree := (.branch false t73756 [(2,t73757),(3,t73758),(6,t73759)])
theorem t41231_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,0,4,8,7] [] [] t41231 = true := by
  dsimp only [t41231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73756_ok,t73757_ok,t73758_ok,t73759_ok]
  decide +kernel
def t41230 : CertTree := (.branch false t73752 [(2,t73753),(3,t73754),(8,t73755)])
theorem t41230_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,8,4,0,7] [] [] t41230 = true := by
  dsimp only [t41230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73752_ok,t73753_ok,t73754_ok,t73755_ok]
  decide +kernel
def t41229 : CertTree := (.branch false t73748 [(2,t73749),(6,t73750),(8,t73751)])
theorem t41229_ok : checkTreeNode 11 72 9 [1,2,0,8,6,5,0,4,0,7] [] [] t41229 = true := by
  dsimp only [t41229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73748_ok,t73749_ok,t73750_ok,t73751_ok]
  decide +kernel
def t41228 : CertTree := (.conflictDup 0 3 4 6)
theorem t41228_ok : checkTreeNode 11 72 9 [1,2,8,0,6,5,0,4,0,7] [] [] t41228 = true := by
  decide +kernel
def t41227 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t41227_ok : checkTreeNode 11 72 9 [1,2,0,0,6,5,0,4,0,7] [8] [] t41227 = true := by
  decide +kernel
def t41226 : CertTree := (.branch false t73744 [(2,t73745),(6,t73746),(8,t73747)])
theorem t41226_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,4,0,8] [] [] t41226 = true := by
  dsimp only [t41226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73744_ok,t73745_ok,t73746_ok,t73747_ok]
  decide +kernel
def t41225 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t41225_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,4,8,0] [] [] t41225 = true := by
  decide +kernel
def t41224 : CertTree := (.conflictDup 3 5 5 7)
theorem t41224_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,8,4,0,0] [] [] t41224 = true := by
  decide +kernel
def t41223 : CertTree := (.conflictDup 0 3 4 6)
theorem t41223_ok : checkTreeNode 11 72 9 [1,2,8,7,6,5,0,4,0,0] [] [] t41223 = true := by
  decide +kernel
def t41222 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c834518828c2),(2,p 0xaaa525054839839ca2c418820c2),(2,p 0x55529281e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t41222_ok : checkTreeNode 11 72 9 [1,2,0,7,6,5,0,4,0,0] [8] [] t41222 = true := by
  decide +kernel
def t41221 : CertTree := (.branch false t73740 [(2,t73741),(4,t73742),(6,t73743)])
theorem t41221_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,4,8,7] [] [] t41221 = true := by
  dsimp only [t41221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73740_ok,t73741_ok,t73742_ok,t73743_ok]
  decide +kernel
def t41220 : CertTree := (.branch false t73736 [(2,t73737),(4,t73738),(8,t73739)])
theorem t41220_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,8,4,0,7] [] [] t41220 = true := by
  dsimp only [t41220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73736_ok,t73737_ok,t73738_ok,t73739_ok]
  decide +kernel
def t41219 : CertTree := (.branch false t73732 [(2,t73733),(6,t73734),(8,t73735)])
theorem t41219_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,0,4,0,7] [] [] t41219 = true := by
  dsimp only [t41219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73732_ok,t73733_ok,t73734_ok,t73735_ok]
  decide +kernel
def t41218 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t41218_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,0,4,0,7] [] [] t41218 = true := by
  decide +kernel
def t41217 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t41217_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,4,0,7] [8] [] t41217 = true := by
  decide +kernel
def t41216 : CertTree := (.branch false t73728 [(2,t73729),(4,t73730),(6,t73731)])
theorem t41216_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,4,7,8] [] [] t41216 = true := by
  dsimp only [t41216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73728_ok,t73729_ok,t73730_ok,t73731_ok]
  decide +kernel
def t41215 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t41215_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,8,4,7,0] [] [] t41215 = true := by
  decide +kernel
def t41214 : CertTree := (.branch false t73724 [(2,t73725),(6,t73726),(9,t73727)])
theorem t41214_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,0,4,7,0] [] [] t41214 = true := by
  dsimp only [t41214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73724_ok,t73725_ok,t73726_ok,t73727_ok]
  decide +kernel
def t41213 : CertTree := (.conflictDup 0 3 7 9)
theorem t41213_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,0,4,7,0] [] [] t41213 = true := by
  decide +kernel
def t41212 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41212_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,4,7,0] [8] [] t41212 = true := by
  decide +kernel
def t41211 : CertTree := (.branch false t73720 [(2,t73721),(6,t73722),(8,t73723)])
theorem t41211_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,4,0,8] [] [] t41211 = true := by
  dsimp only [t41211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73720_ok,t73721_ok,t73722_ok,t73723_ok]
  decide +kernel
def t41210 : CertTree := (.conflictDup 4 6 7 9)
theorem t41210_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,4,8,0] [] [] t41210 = true := by
  decide +kernel
def t41209 : CertTree := (.conflictDup 4 6 6 8)
theorem t41209_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,8,4,0,0] [] [] t41209 = true := by
  decide +kernel
def t41208 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c8),(2,p 0xaaa525054839839ca),(2,p 0x55529281e39cc),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t41208_ok : checkTreeNode 11 72 9 [1,2,8,6,7,5,0,4,0,0] [] [] t41208 = true := by
  decide +kernel
def t41207 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c834518828c2),(2,p 0xaaa525054839839ca2c418820c2),(2,p 0x55529281e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t41207_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,4,0,0] [8] [] t41207 = true := by
  decide +kernel
def t41206 : CertTree := (.advance 0 3 t73719)
theorem t41206_ok : checkTreeNode 11 72 9 [1,2,6,0,0,5,0,4,0,7] [] [] t41206 = true := by
  dsimp only [t41206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73719_ok]
  decide +kernel
def t19787 : CertTree := (.branch false t41267 [(2,t41268),(3,t41269),(4,t41270),(6,t41271)])
theorem t19787_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,4,7,6] [] [] t19787 = true := by
  dsimp only [t19787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41267_ok,t41268_ok,t41269_ok,t41270_ok,t41271_ok]
  decide +kernel
def t19786 : CertTree := (.branch false t41262 [(2,t41263),(3,t41264),(4,t41265),(8,t41266)])
theorem t19786_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,7,4,0,6] [] [] t19786 = true := by
  dsimp only [t19786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41262_ok,t41263_ok,t41264_ok,t41265_ok,t41266_ok]
  decide +kernel
def t19785 : CertTree := (.branch false t41257 [(2,t41258),(3,t41259),(6,t41260),(8,t41261)])
theorem t19785_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,0,4,0,6] [] [] t19785 = true := by
  dsimp only [t19785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41257_ok,t41258_ok,t41259_ok,t41260_ok,t41261_ok]
  decide +kernel
def t19784 : CertTree := (.branch false t41252 [(2,t41253),(4,t41254),(6,t41255),(8,t41256)])
theorem t19784_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,0,4,0,6] [] [] t19784 = true := by
  dsimp only [t19784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41252_ok,t41253_ok,t41254_ok,t41255_ok,t41256_ok]
  decide +kernel
def t19783 : CertTree := (.branch false t41247 [(3,t41248),(4,t41249),(6,t41250),(8,t41251)])
theorem t19783_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,0,4,0,6] [] [] t19783 = true := by
  dsimp only [t19783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41247_ok,t41248_ok,t41249_ok,t41250_ok,t41251_ok]
  decide +kernel
def t19782 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t19782_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,4,0,6] [7] [] t19782 = true := by
  decide +kernel
def t19781 : CertTree := (.branch false t41242 [(2,t41243),(3,t41244),(4,t41245),(6,t41246)])
theorem t19781_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,4,6,7] [] [] t19781 = true := by
  dsimp only [t19781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41242_ok,t41243_ok,t41244_ok,t41245_ok,t41246_ok]
  decide +kernel
def t19780 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t19780_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,7,4,6,0] [] [] t19780 = true := by
  decide +kernel
def t19779 : CertTree := (.branch false t41237 [(2,t41238),(3,t41239),(6,t41240),(9,t41241)])
theorem t19779_ok : checkTreeNode 11 72 8 [1,2,0,0,7,5,0,4,6,0] [] [] t19779 = true := by
  dsimp only [t19779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41237_ok,t41238_ok,t41239_ok,t41240_ok,t41241_ok]
  decide +kernel
def t19778 : CertTree := (.branch false t41232 [(2,t41233),(4,t41234),(6,t41235),(9,t41236)])
theorem t19778_ok : checkTreeNode 11 72 8 [1,2,0,7,0,5,0,4,6,0] [] [] t19778 = true := by
  dsimp only [t19778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41232_ok,t41233_ok,t41234_ok,t41235_ok,t41236_ok]
  decide +kernel
def t19777 : CertTree := (.conflictDup 0 3 7 9)
theorem t19777_ok : checkTreeNode 11 72 8 [1,2,7,0,0,5,0,4,6,0] [] [] t19777 = true := by
  decide +kernel
def t19776 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t19776_ok : checkTreeNode 11 72 8 [1,2,0,0,0,5,0,4,6,0] [7] [] t19776 = true := by
  decide +kernel
def t19775 : CertTree := (.branch false t41227 [(2,t41228),(3,t41229),(6,t41230),(8,t41231)])
theorem t19775_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,4,0,7] [] [] t19775 = true := by
  dsimp only [t19775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41227_ok,t41228_ok,t41229_ok,t41230_ok,t41231_ok]
  decide +kernel
def t19774 : CertTree := (.conflictDup 4 6 7 9)
theorem t19774_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,4,7,0] [] [] t19774 = true := by
  decide +kernel
def t19773 : CertTree := (.conflictDup 4 6 6 8)
theorem t19773_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,7,4,0,0] [] [] t19773 = true := by
  decide +kernel
def t19772 : CertTree := (.branch false t41222 [(2,t41223),(6,t41224),(8,t41225),(9,t41226)])
theorem t19772_ok : checkTreeNode 11 72 8 [1,2,0,7,6,5,0,4,0,0] [] [] t19772 = true := by
  dsimp only [t19772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41222_ok,t41223_ok,t41224_ok,t41225_ok,t41226_ok]
  decide +kernel
def t19771 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839468c41862083102),(2500,p 0x5494a439ce),(1667,p 0x2a4a52)] [])
theorem t19771_ok : checkTreeNode 11 72 8 [1,2,7,0,6,5,0,4,0,0] [] [] t19771 = true := by
  decide +kernel
def t19770 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t19770_ok : checkTreeNode 11 72 8 [1,2,0,0,6,5,0,4,0,0] [7] [] t19770 = true := by
  decide +kernel
def t19769 : CertTree := (.branch false t41217 [(2,t41218),(4,t41219),(6,t41220),(8,t41221)])
theorem t19769_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,4,0,7] [] [] t19769 = true := by
  dsimp only [t19769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41217_ok,t41218_ok,t41219_ok,t41220_ok,t41221_ok]
  decide +kernel
def t19768 : CertTree := (.branch false t41212 [(2,t41213),(4,t41214),(6,t41215),(9,t41216)])
theorem t19768_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,4,7,0] [] [] t19768 = true := by
  dsimp only [t19768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41212_ok,t41213_ok,t41214_ok,t41215_ok,t41216_ok]
  decide +kernel
def t19767 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19767_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,7,4,0,0] [] [] t19767 = true := by
  decide +kernel
def t19766 : CertTree := (.branch false t41207 [(2,t41208),(6,t41209),(8,t41210),(9,t41211)])
theorem t19766_ok : checkTreeNode 11 72 8 [1,2,0,6,7,5,0,4,0,0] [] [] t19766 = true := by
  dsimp only [t19766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41207_ok,t41208_ok,t41209_ok,t41210_ok,t41211_ok]
  decide +kernel
def t19765 : CertTree := (.dual 8 [(1,p 0x55529282239cc3452902946),(1,p 0x2a5252447398314a),(2,p 0xa92948739c294a),(1,p 0x5294)] [])
theorem t19765_ok : checkTreeNode 11 72 8 [1,2,7,6,0,5,0,4,0,0] [] [] t19765 = true := by
  decide +kernel
def t19764 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19764_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,4,0,0] [7] [] t19764 = true := by
  decide +kernel
def t19763 : CertTree := (.advance 1 3 t41206)
theorem t19763_ok : checkTreeNode 11 72 8 [1,2,6,0,0,5,0,4,0,7] [] [] t19763 = true := by
  dsimp only [t19763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41206_ok]
  decide +kernel
def t19762 : CertTree := (.dual 10000 [(1111,p 0x15294914a4111ce61a58841842082102),(2222,p 0xa94a4911ce61a2108),(2223,p 0x294a162108)] [])
theorem t19762_ok : checkTreeNode 11 72 8 [1,2,6,0,0,5,0,4,7,0] [] [] t19762 = true := by
  decide +kernel
def t19761 : CertTree := (.dual 8 [(1,p 0x55529281a58a41842082102),(1,p 0x54a4a46922106),(2,p 0x5494a4294a),(1,p 0x5294)] [])
theorem t19761_ok : checkTreeNode 11 72 8 [1,2,6,0,0,5,7,4,0,0] [] [] t19761 = true := by
  decide +kernel
def t19760 : CertTree := (.dual 10000 [(1111,p 0x1554a4a0990730839468a41852082902),(741,p 0x1525292239cc),(3704,p 0x2a4a52)] [])
theorem t19760_ok : checkTreeNode 11 72 8 [1,2,6,0,7,5,0,4,0,0] [] [] t19760 = true := by
  decide +kernel
def t19759 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19759_ok : checkTreeNode 11 72 8 [1,2,6,7,0,5,0,4,0,0] [] [] t19759 = true := by
  decide +kernel
def t19758 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t19758_ok : checkTreeNode 11 72 8 [1,2,6,0,0,5,0,4,0,0] [7] [] t19758 = true := by
  decide +kernel
def t7107 : CertTree := (.branch false t19782 [(2,t19783),(3,t19784),(4,t19785),(6,t19786),(8,t19787)])
theorem t7107_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,4,0,6] [] [] t7107 = true := by
  dsimp only [t7107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19782_ok,t19783_ok,t19784_ok,t19785_ok,t19786_ok,t19787_ok]
  decide +kernel
def t7106 : CertTree := (.branch false t19776 [(2,t19777),(3,t19778),(4,t19779),(6,t19780),(9,t19781)])
theorem t7106_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,4,6,0] [] [] t7106 = true := by
  dsimp only [t7106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19776_ok,t19777_ok,t19778_ok,t19779_ok,t19780_ok,t19781_ok]
  decide +kernel
def t7105 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t7105_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,6,4,0,0] [] [] t7105 = true := by
  decide +kernel
def t7104 : CertTree := (.branch false t19770 [(2,t19771),(3,t19772),(6,t19773),(8,t19774),(9,t19775)])
theorem t7104_ok : checkTreeNode 11 72 7 [1,2,0,0,6,5,0,4,0,0] [] [] t7104 = true := by
  dsimp only [t7104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19770_ok,t19771_ok,t19772_ok,t19773_ok,t19774_ok,t19775_ok]
  decide +kernel
def t7103 : CertTree := (.branch false t19764 [(2,t19765),(4,t19766),(6,t19767),(8,t19768),(9,t19769)])
theorem t7103_ok : checkTreeNode 11 72 7 [1,2,0,6,0,5,0,4,0,0] [] [] t7103 = true := by
  dsimp only [t7103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19764_ok,t19765_ok,t19766_ok,t19767_ok,t19768_ok,t19769_ok]
  decide +kernel
def t7102 : CertTree := (.branch false t19758 [(3,t19759),(4,t19760),(6,t19761),(8,t19762),(9,t19763)])
theorem t7102_ok : checkTreeNode 11 72 7 [1,2,6,0,0,5,0,4,0,0] [] [] t7102 = true := by
  dsimp only [t7102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19758_ok,t19759_ok,t19760_ok,t19761_ok,t19762_ok,t19763_ok]
  decide +kernel
def t7101 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t7101_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,4,0,0] [6] [] t7101 = true := by
  decide +kernel
def t2011 : CertTree := (.branch false t7101 [(2,t7102),(3,t7103),(4,t7104),(6,t7105),(8,t7106),(9,t7107)])
theorem t2011_ok : checkTreeNode 11 72 6 [1,2,0,0,0,5,0,4,0,0] [] [] t2011 = true := by
  dsimp only [t2011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7101_ok,t7102_ok,t7103_ok,t7104_ok,t7105_ok,t7106_ok,t7107_ok]
  decide +kernel
end Pure11L72
