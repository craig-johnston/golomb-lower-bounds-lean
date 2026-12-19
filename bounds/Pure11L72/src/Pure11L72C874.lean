import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224538 : CertTree := (.conflictDup 0 4 7 10)
theorem t224538_ok : checkTreeNode 11 72 15 [4,1,14,3,6,7,11,12,8,2] [] [] t224538 = true := by
  decide +kernel
def t224537 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t224537_ok : checkTreeNode 11 72 15 [4,1,0,3,6,7,11,12,8,2] [14] [] t224537 = true := by
  decide +kernel
def t224536 : CertTree := (.conflictDup 1 4 6 10)
theorem t224536_ok : checkTreeNode 11 72 15 [3,1,14,10,9,8,12,6,5,2] [] [] t224536 = true := by
  decide +kernel
def t224535 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t224535_ok : checkTreeNode 11 72 15 [3,1,0,10,9,8,12,6,5,2] [14] [] t224535 = true := by
  decide +kernel
def t224534 : CertTree := (.conflictDup 0 4 5 9)
theorem t224534_ok : checkTreeNode 11 72 15 [3,1,14,12,8,9,10,6,5,2] [] [] t224534 = true := by
  decide +kernel
def t224533 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t224533_ok : checkTreeNode 11 72 15 [3,1,0,12,8,9,10,6,5,2] [14] [] t224533 = true := by
  decide +kernel
def t224532 : CertTree := (.conflictDup 2 4 6 10)
theorem t224532_ok : checkTreeNode 11 72 15 [3,1,14,9,8,12,10,6,5,2] [] [] t224532 = true := by
  decide +kernel
def t224531 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t224531_ok : checkTreeNode 11 72 15 [3,1,0,9,8,12,10,6,5,2] [14] [] t224531 = true := by
  decide +kernel
def t224530 : CertTree := (.conflictDup 1 4 6 9)
theorem t224530_ok : checkTreeNode 11 72 15 [3,1,14,8,9,10,12,6,5,2] [] [] t224530 = true := by
  decide +kernel
def t224529 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t224529_ok : checkTreeNode 11 72 15 [3,1,0,8,9,10,12,6,5,2] [14] [] t224529 = true := by
  decide +kernel
def t217027 : CertTree := (.branch false t224537 [(2,t224538)])
theorem t217027_ok : checkTreeNode 11 72 14 [4,1,0,3,6,7,11,12,8,2] [] [] t217027 = true := by
  dsimp only [t217027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224537_ok,t224538_ok]
  decide +kernel
def t217023 : CertTree := (.branch false t224535 [(2,t224536)])
theorem t217023_ok : checkTreeNode 11 72 14 [3,1,0,10,9,8,12,6,5,2] [] [] t217023 = true := by
  dsimp only [t217023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224535_ok,t224536_ok]
  decide +kernel
def t217022 : CertTree := (.branch false t224533 [(2,t224534)])
theorem t217022_ok : checkTreeNode 11 72 14 [3,1,0,12,8,9,10,6,5,2] [] [] t217022 = true := by
  dsimp only [t217022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224533_ok,t224534_ok]
  decide +kernel
def t217021 : CertTree := (.branch false t224531 [(2,t224532)])
theorem t217021_ok : checkTreeNode 11 72 14 [3,1,0,9,8,12,10,6,5,2] [] [] t217021 = true := by
  dsimp only [t217021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224531_ok,t224532_ok]
  decide +kernel
def t217020 : CertTree := (.branch false t224529 [(2,t224530)])
theorem t217020_ok : checkTreeNode 11 72 14 [3,1,0,8,9,10,12,6,5,2] [] [] t217020 = true := by
  dsimp only [t217020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224529_ok,t224530_ok]
  decide +kernel
def t201891 : CertTree := (.conflictDup 4 6 6 8)
theorem t201891_ok : checkTreeNode 11 72 13 [4,1,0,3,6,12,11,7,8,2] [] [] t201891 = true := by
  decide +kernel
def t201890 : CertTree := (.conflictDup 0 3 7 10)
theorem t201890_ok : checkTreeNode 11 72 13 [4,1,12,3,6,0,11,7,8,2] [] [] t201890 = true := by
  decide +kernel
def t201889 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201889_ok : checkTreeNode 11 72 13 [4,1,0,3,6,0,11,7,8,2] [12] [] t201889 = true := by
  decide +kernel
def t201888 : CertTree := (.conflictDup 3 6 7 10)
theorem t201888_ok : checkTreeNode 11 72 13 [4,1,0,3,6,12,7,11,8,2] [] [] t201888 = true := by
  decide +kernel
def t201887 : CertTree := (.conflictDup 2 5 7 10)
theorem t201887_ok : checkTreeNode 11 72 13 [4,1,12,3,6,0,7,11,8,2] [] [] t201887 = true := by
  decide +kernel
def t201886 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201886_ok : checkTreeNode 11 72 13 [4,1,0,3,6,0,7,11,8,2] [12] [] t201886 = true := by
  decide +kernel
def t201885 : CertTree := (.conflictDup 3 6 7 9)
theorem t201885_ok : checkTreeNode 11 72 13 [4,1,0,3,6,11,7,12,8,2] [] [] t201885 = true := by
  decide +kernel
def t201884 : CertTree := (.conflictDup 0 3 4 6)
theorem t201884_ok : checkTreeNode 11 72 13 [4,1,12,3,6,11,7,0,8,2] [] [] t201884 = true := by
  decide +kernel
def t201883 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t201883_ok : checkTreeNode 11 72 13 [4,1,0,3,6,11,7,0,8,2] [12] [] t201883 = true := by
  decide +kernel
def t201882 : CertTree := (.conflictDup 5 7 7 9)
theorem t201882_ok : checkTreeNode 11 72 13 [4,1,0,3,6,7,12,11,8,2] [] [] t201882 = true := by
  decide +kernel
def t201881 : CertTree := (.conflictDup 2 5 7 10)
theorem t201881_ok : checkTreeNode 11 72 13 [4,1,12,3,6,7,0,11,8,2] [] [] t201881 = true := by
  decide +kernel
def t201880 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t201880_ok : checkTreeNode 11 72 13 [4,1,0,3,6,7,0,11,8,2] [12] [] t201880 = true := by
  decide +kernel
def t201879 : CertTree := (.advance 4 6 t217027)
theorem t201879_ok : checkTreeNode 11 72 13 [4,1,0,3,6,7,11,12,8,2] [] [] t201879 = true := by
  dsimp only [t201879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217027_ok]
  decide +kernel
def t201878 : CertTree := (.conflictDup 1 3 4 6)
theorem t201878_ok : checkTreeNode 11 72 13 [4,1,12,3,6,7,11,0,8,2] [] [] t201878 = true := by
  decide +kernel
def t201877 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t201877_ok : checkTreeNode 11 72 13 [4,1,0,3,6,7,11,0,8,2] [12] [] t201877 = true := by
  decide +kernel
def t201857 : CertTree := (.conflictDup 4 6 6 10)
theorem t201857_ok : checkTreeNode 11 72 13 [3,1,0,10,12,9,8,6,5,2] [] [] t201857 = true := by
  decide +kernel
def t201856 : CertTree := (.conflictDup 1 3 7 10)
theorem t201856_ok : checkTreeNode 11 72 13 [3,1,12,10,0,9,8,6,5,2] [] [] t201856 = true := by
  decide +kernel
def t201855 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201855_ok : checkTreeNode 11 72 13 [3,1,0,10,0,9,8,6,5,2] [12] [] t201855 = true := by
  decide +kernel
def t201854 : CertTree := (.conflictDup 3 5 6 10)
theorem t201854_ok : checkTreeNode 11 72 13 [3,1,0,9,12,10,8,6,5,2] [] [] t201854 = true := by
  decide +kernel
def t201853 : CertTree := (.conflictDup 1 3 7 10)
theorem t201853_ok : checkTreeNode 11 72 13 [3,1,12,9,0,10,8,6,5,2] [] [] t201853 = true := by
  decide +kernel
def t201852 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201852_ok : checkTreeNode 11 72 13 [3,1,0,9,0,10,8,6,5,2] [12] [] t201852 = true := by
  decide +kernel
def t201851 : CertTree := (.conflictDup 3 5 6 10)
theorem t201851_ok : checkTreeNode 11 72 13 [3,1,0,12,10,8,9,6,5,2] [] [] t201851 = true := by
  decide +kernel
def t201850 : CertTree := (.conflictDup 1 3 7 10)
theorem t201850_ok : checkTreeNode 11 72 13 [3,1,12,0,10,8,9,6,5,2] [] [] t201850 = true := by
  decide +kernel
def t201849 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t201849_ok : checkTreeNode 11 72 13 [3,1,0,0,10,8,9,6,5,2] [12] [] t201849 = true := by
  decide +kernel
def t201848 : CertTree := (.conflictDup 3 5 6 10)
theorem t201848_ok : checkTreeNode 11 72 13 [3,1,0,10,12,8,9,6,5,2] [] [] t201848 = true := by
  decide +kernel
def t201847 : CertTree := (.conflictDup 1 3 7 10)
theorem t201847_ok : checkTreeNode 11 72 13 [3,1,12,10,0,8,9,6,5,2] [] [] t201847 = true := by
  decide +kernel
def t201846 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201846_ok : checkTreeNode 11 72 13 [3,1,0,10,0,8,9,6,5,2] [12] [] t201846 = true := by
  decide +kernel
def t201845 : CertTree := (.conflictDup 3 5 6 9)
theorem t201845_ok : checkTreeNode 11 72 13 [3,1,0,12,9,8,10,6,5,2] [] [] t201845 = true := by
  decide +kernel
def t201844 : CertTree := (.conflictDup 1 3 7 10)
theorem t201844_ok : checkTreeNode 11 72 13 [3,1,12,0,9,8,10,6,5,2] [] [] t201844 = true := by
  decide +kernel
def t201843 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t201843_ok : checkTreeNode 11 72 13 [3,1,0,0,9,8,10,6,5,2] [12] [] t201843 = true := by
  decide +kernel
def t201842 : CertTree := (.advance 7 10 t217023)
theorem t201842_ok : checkTreeNode 11 72 13 [3,1,0,10,9,8,12,6,5,2] [] [] t201842 = true := by
  dsimp only [t201842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217023_ok]
  decide +kernel
def t201841 : CertTree := (.conflictDup 1 3 7 10)
theorem t201841_ok : checkTreeNode 11 72 13 [3,1,12,10,9,8,0,6,5,2] [] [] t201841 = true := by
  decide +kernel
def t201840 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201840_ok : checkTreeNode 11 72 13 [3,1,0,10,9,8,0,6,5,2] [12] [] t201840 = true := by
  decide +kernel
def t201839 : CertTree := (.conflictDup 3 5 6 9)
theorem t201839_ok : checkTreeNode 11 72 13 [3,1,0,9,12,8,10,6,5,2] [] [] t201839 = true := by
  decide +kernel
def t201838 : CertTree := (.conflictDup 1 3 7 10)
theorem t201838_ok : checkTreeNode 11 72 13 [3,1,12,9,0,8,10,6,5,2] [] [] t201838 = true := by
  decide +kernel
def t201837 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t201837_ok : checkTreeNode 11 72 13 [3,1,0,9,0,8,10,6,5,2] [12] [] t201837 = true := by
  decide +kernel
def t201836 : CertTree := (.conflictDup 4 6 6 8)
theorem t201836_ok : checkTreeNode 11 72 13 [3,1,0,9,10,8,12,6,5,2] [] [] t201836 = true := by
  decide +kernel
def t201835 : CertTree := (.conflictDup 1 3 7 10)
theorem t201835_ok : checkTreeNode 11 72 13 [3,1,12,9,10,8,0,6,5,2] [] [] t201835 = true := by
  decide +kernel
def t201834 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201834_ok : checkTreeNode 11 72 13 [3,1,0,9,10,8,0,6,5,2] [12] [] t201834 = true := by
  decide +kernel
def t201833 : CertTree := (.conflictDup 3 5 6 9)
theorem t201833_ok : checkTreeNode 11 72 13 [3,1,0,12,8,10,9,6,5,2] [] [] t201833 = true := by
  decide +kernel
def t201832 : CertTree := (.conflictDup 1 3 7 10)
theorem t201832_ok : checkTreeNode 11 72 13 [3,1,12,0,8,10,9,6,5,2] [] [] t201832 = true := by
  decide +kernel
def t201831 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t201831_ok : checkTreeNode 11 72 13 [3,1,0,0,8,10,9,6,5,2] [12] [] t201831 = true := by
  decide +kernel
def t201830 : CertTree := (.conflictDup 4 6 6 9)
theorem t201830_ok : checkTreeNode 11 72 13 [3,1,0,10,8,12,9,6,5,2] [] [] t201830 = true := by
  decide +kernel
def t201829 : CertTree := (.conflictDup 1 3 7 10)
theorem t201829_ok : checkTreeNode 11 72 13 [3,1,12,10,8,0,9,6,5,2] [] [] t201829 = true := by
  decide +kernel
def t201828 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t201828_ok : checkTreeNode 11 72 13 [3,1,0,10,8,0,9,6,5,2] [12] [] t201828 = true := by
  decide +kernel
def t201827 : CertTree := (.advance 7 10 t217022)
theorem t201827_ok : checkTreeNode 11 72 13 [3,1,0,12,8,9,10,6,5,2] [] [] t201827 = true := by
  dsimp only [t201827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217022_ok]
  decide +kernel
def t201826 : CertTree := (.conflictDup 1 3 7 10)
theorem t201826_ok : checkTreeNode 11 72 13 [3,1,12,0,8,9,10,6,5,2] [] [] t201826 = true := by
  decide +kernel
def t201825 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t201825_ok : checkTreeNode 11 72 13 [3,1,0,0,8,9,10,6,5,2] [12] [] t201825 = true := by
  decide +kernel
def t201824 : CertTree := (.conflictDup 3 5 6 8)
theorem t201824_ok : checkTreeNode 11 72 13 [3,1,0,10,8,9,12,6,5,2] [] [] t201824 = true := by
  decide +kernel
def t201823 : CertTree := (.conflictDup 1 3 7 10)
theorem t201823_ok : checkTreeNode 11 72 13 [3,1,12,10,8,9,0,6,5,2] [] [] t201823 = true := by
  decide +kernel
def t201822 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201822_ok : checkTreeNode 11 72 13 [3,1,0,10,8,9,0,6,5,2] [12] [] t201822 = true := by
  decide +kernel
def t201821 : CertTree := (.advance 7 10 t217021)
theorem t201821_ok : checkTreeNode 11 72 13 [3,1,0,9,8,12,10,6,5,2] [] [] t201821 = true := by
  dsimp only [t201821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217021_ok]
  decide +kernel
def t201820 : CertTree := (.conflictDup 1 3 7 10)
theorem t201820_ok : checkTreeNode 11 72 13 [3,1,12,9,8,0,10,6,5,2] [] [] t201820 = true := by
  decide +kernel
def t201819 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t201819_ok : checkTreeNode 11 72 13 [3,1,0,9,8,0,10,6,5,2] [12] [] t201819 = true := by
  decide +kernel
def t201818 : CertTree := (.conflictDup 4 6 6 8)
theorem t201818_ok : checkTreeNode 11 72 13 [3,1,0,9,8,10,12,6,5,2] [] [] t201818 = true := by
  decide +kernel
def t201817 : CertTree := (.conflictDup 1 3 7 10)
theorem t201817_ok : checkTreeNode 11 72 13 [3,1,12,9,8,10,0,6,5,2] [] [] t201817 = true := by
  decide +kernel
def t201816 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201816_ok : checkTreeNode 11 72 13 [3,1,0,9,8,10,0,6,5,2] [12] [] t201816 = true := by
  decide +kernel
def t201815 : CertTree := (.conflictDup 4 6 6 10)
theorem t201815_ok : checkTreeNode 11 72 13 [3,1,0,8,12,10,9,6,5,2] [] [] t201815 = true := by
  decide +kernel
def t201814 : CertTree := (.conflictDup 1 3 7 10)
theorem t201814_ok : checkTreeNode 11 72 13 [3,1,12,8,0,10,9,6,5,2] [] [] t201814 = true := by
  decide +kernel
def t201813 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t201813_ok : checkTreeNode 11 72 13 [3,1,0,8,0,10,9,6,5,2] [12] [] t201813 = true := by
  decide +kernel
def t201812 : CertTree := (.conflictDup 4 6 6 10)
theorem t201812_ok : checkTreeNode 11 72 13 [3,1,0,8,10,12,9,6,5,2] [] [] t201812 = true := by
  decide +kernel
def t201811 : CertTree := (.conflictDup 1 3 7 10)
theorem t201811_ok : checkTreeNode 11 72 13 [3,1,12,8,10,0,9,6,5,2] [] [] t201811 = true := by
  decide +kernel
def t201810 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t201810_ok : checkTreeNode 11 72 13 [3,1,0,8,10,0,9,6,5,2] [12] [] t201810 = true := by
  decide +kernel
def t201809 : CertTree := (.conflictDup 4 6 6 9)
theorem t201809_ok : checkTreeNode 11 72 13 [3,1,0,8,12,9,10,6,5,2] [] [] t201809 = true := by
  decide +kernel
def t201808 : CertTree := (.conflictDup 1 3 7 10)
theorem t201808_ok : checkTreeNode 11 72 13 [3,1,12,8,0,9,10,6,5,2] [] [] t201808 = true := by
  decide +kernel
def t201807 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t201807_ok : checkTreeNode 11 72 13 [3,1,0,8,0,9,10,6,5,2] [12] [] t201807 = true := by
  decide +kernel
def t201806 : CertTree := (.conflictDup 3 5 6 8)
theorem t201806_ok : checkTreeNode 11 72 13 [3,1,0,8,10,9,12,6,5,2] [] [] t201806 = true := by
  decide +kernel
def t201805 : CertTree := (.conflictDup 1 3 7 10)
theorem t201805_ok : checkTreeNode 11 72 13 [3,1,12,8,10,9,0,6,5,2] [] [] t201805 = true := by
  decide +kernel
def t201804 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201804_ok : checkTreeNode 11 72 13 [3,1,0,8,10,9,0,6,5,2] [12] [] t201804 = true := by
  decide +kernel
def t201803 : CertTree := (.conflictDup 4 6 6 9)
theorem t201803_ok : checkTreeNode 11 72 13 [3,1,0,8,9,12,10,6,5,2] [] [] t201803 = true := by
  decide +kernel
def t201802 : CertTree := (.conflictDup 1 3 7 10)
theorem t201802_ok : checkTreeNode 11 72 13 [3,1,12,8,9,0,10,6,5,2] [] [] t201802 = true := by
  decide +kernel
def t201801 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t201801_ok : checkTreeNode 11 72 13 [3,1,0,8,9,0,10,6,5,2] [12] [] t201801 = true := by
  decide +kernel
def t201800 : CertTree := (.advance 7 10 t217020)
theorem t201800_ok : checkTreeNode 11 72 13 [3,1,0,8,9,10,12,6,5,2] [] [] t201800 = true := by
  dsimp only [t201800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217020_ok]
  decide +kernel
def t201799 : CertTree := (.conflictDup 1 3 7 10)
theorem t201799_ok : checkTreeNode 11 72 13 [3,1,12,8,9,10,0,6,5,2] [] [] t201799 = true := by
  decide +kernel
def t201798 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t201798_ok : checkTreeNode 11 72 13 [3,1,0,8,9,10,0,6,5,2] [12] [] t201798 = true := by
  decide +kernel
def t175369 : CertTree := (.branch false t201889 [(2,t201890),(5,t201891)])
theorem t175369_ok : checkTreeNode 11 72 12 [4,1,0,3,6,0,11,7,8,2] [] [] t175369 = true := by
  dsimp only [t175369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201889_ok,t201890_ok,t201891_ok]
  decide +kernel
def t175368 : CertTree := (.conflictDup 4 6 7 10)
theorem t175368_ok : checkTreeNode 11 72 12 [4,1,0,3,6,11,0,7,8,2] [] [] t175368 = true := by
  decide +kernel
def t175367 : CertTree := (.conflictDup 1 4 7 9)
theorem t175367_ok : checkTreeNode 11 72 12 [4,1,11,3,6,0,0,7,8,2] [] [] t175367 = true := by
  decide +kernel
def t175366 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t175366_ok : checkTreeNode 11 72 12 [4,1,0,3,6,0,0,7,8,2] [11] [] t175366 = true := by
  decide +kernel
def t175365 : CertTree := (.conflictDup 5 7 7 10)
theorem t175365_ok : checkTreeNode 11 72 12 [4,1,0,3,6,11,8,7,10,2] [] [] t175365 = true := by
  decide +kernel
def t175364 : CertTree := (.conflictDup 1 3 8 10)
theorem t175364_ok : checkTreeNode 11 72 12 [4,1,11,3,6,0,8,7,10,2] [] [] t175364 = true := by
  decide +kernel
def t175363 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t175363_ok : checkTreeNode 11 72 12 [4,1,0,3,6,0,8,7,10,2] [11] [] t175363 = true := by
  decide +kernel
def t175362 : CertTree := (.conflictDup 5 7 7 9)
theorem t175362_ok : checkTreeNode 11 72 12 [4,1,0,3,6,10,8,7,11,2] [] [] t175362 = true := by
  decide +kernel
def t175361 : CertTree := (.conflictDup 1 4 6 8)
theorem t175361_ok : checkTreeNode 11 72 12 [4,1,11,3,6,10,8,7,0,2] [] [] t175361 = true := by
  decide +kernel
def t175360 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175360_ok : checkTreeNode 11 72 12 [4,1,0,3,6,10,8,7,0,2] [11] [] t175360 = true := by
  decide +kernel
def t175359 : CertTree := (.branch false t201886 [(2,t201887),(5,t201888)])
theorem t175359_ok : checkTreeNode 11 72 12 [4,1,0,3,6,0,7,11,8,2] [] [] t175359 = true := by
  dsimp only [t175359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201886_ok,t201887_ok,t201888_ok]
  decide +kernel
def t175358 : CertTree := (.branch false t201883 [(2,t201884),(7,t201885)])
theorem t175358_ok : checkTreeNode 11 72 12 [4,1,0,3,6,11,7,0,8,2] [] [] t175358 = true := by
  dsimp only [t175358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201883_ok,t201884_ok,t201885_ok]
  decide +kernel
def t175357 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t175357_ok : checkTreeNode 11 72 12 [4,1,11,3,6,0,7,0,8,2] [] [] t175357 = true := by
  decide +kernel
def t175356 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t175356_ok : checkTreeNode 11 72 12 [4,1,0,3,6,0,7,0,8,2] [11] [] t175356 = true := by
  decide +kernel
def t175355 : CertTree := (.conflictDup 3 6 7 10)
theorem t175355_ok : checkTreeNode 11 72 12 [4,1,0,3,6,11,7,8,10,2] [] [] t175355 = true := by
  decide +kernel
def t175354 : CertTree := (.conflictDup 1 3 8 10)
theorem t175354_ok : checkTreeNode 11 72 12 [4,1,11,3,6,0,7,8,10,2] [] [] t175354 = true := by
  decide +kernel
def t175353 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t175353_ok : checkTreeNode 11 72 12 [4,1,0,3,6,0,7,8,10,2] [11] [] t175353 = true := by
  decide +kernel
def t175352 : CertTree := (.conflictDup 3 6 7 9)
theorem t175352_ok : checkTreeNode 11 72 12 [4,1,0,3,6,10,7,8,11,2] [] [] t175352 = true := by
  decide +kernel
def t175351 : CertTree := (.conflictDup 1 4 6 8)
theorem t175351_ok : checkTreeNode 11 72 12 [4,1,11,3,6,10,7,8,0,2] [] [] t175351 = true := by
  decide +kernel
def t175350 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175350_ok : checkTreeNode 11 72 12 [4,1,0,3,6,10,7,8,0,2] [11] [] t175350 = true := by
  decide +kernel
def t175349 : CertTree := (.conflictDup 4 7 7 9)
theorem t175349_ok : checkTreeNode 11 72 12 [4,1,0,3,6,8,7,11,10,2] [] [] t175349 = true := by
  decide +kernel
def t175348 : CertTree := (.conflictDup 1 3 8 10)
theorem t175348_ok : checkTreeNode 11 72 12 [4,1,11,3,6,8,7,0,10,2] [] [] t175348 = true := by
  decide +kernel
def t175347 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175347_ok : checkTreeNode 11 72 12 [4,1,0,3,6,8,7,0,10,2] [11] [] t175347 = true := by
  decide +kernel
def t175346 : CertTree := (.branch false t201880 [(2,t201881),(6,t201882)])
theorem t175346_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,0,11,8,2] [] [] t175346 = true := by
  dsimp only [t175346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201880_ok,t201881_ok,t201882_ok]
  decide +kernel
def t175345 : CertTree := (.branch false t201877 [(2,t201878),(7,t201879)])
theorem t175345_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,11,0,8,2] [] [] t175345 = true := by
  dsimp only [t175345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201877_ok,t201878_ok,t201879_ok]
  decide +kernel
def t175344 : CertTree := (.conflictDup 0 3 3 6)
theorem t175344_ok : checkTreeNode 11 72 12 [4,1,11,3,6,7,0,0,8,2] [] [] t175344 = true := by
  decide +kernel
def t175343 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t175343_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,0,0,8,2] [11] [] t175343 = true := by
  decide +kernel
def t175342 : CertTree := (.conflictDup 5 7 7 9)
theorem t175342_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,11,8,10,2] [] [] t175342 = true := by
  decide +kernel
def t175341 : CertTree := (.conflictDup 1 3 8 10)
theorem t175341_ok : checkTreeNode 11 72 12 [4,1,11,3,6,7,0,8,10,2] [] [] t175341 = true := by
  decide +kernel
def t175340 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t175340_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,0,8,10,2] [11] [] t175340 = true := by
  decide +kernel
def t175339 : CertTree := (.conflictDup 4 6 8 10)
theorem t175339_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,10,8,11,2] [] [] t175339 = true := by
  decide +kernel
def t175338 : CertTree := (.conflictDup 0 5 5 8)
theorem t175338_ok : checkTreeNode 11 72 12 [4,1,11,3,6,7,10,8,0,2] [] [] t175338 = true := by
  decide +kernel
def t175337 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175337_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,10,8,0,2] [11] [] t175337 = true := by
  decide +kernel
def t175336 : CertTree := (.conflictDup 4 7 7 9)
theorem t175336_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,8,11,10,2] [] [] t175336 = true := by
  decide +kernel
def t175335 : CertTree := (.conflictDup 1 3 8 10)
theorem t175335_ok : checkTreeNode 11 72 12 [4,1,11,3,6,7,8,0,10,2] [] [] t175335 = true := by
  decide +kernel
def t175334 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175334_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,8,0,10,2] [11] [] t175334 = true := by
  decide +kernel
def t175333 : CertTree := (.conflictDup 4 6 8 10)
theorem t175333_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,8,10,11,2] [] [] t175333 = true := by
  decide +kernel
def t175332 : CertTree := (.conflictDup 0 5 5 8)
theorem t175332_ok : checkTreeNode 11 72 12 [4,1,11,3,6,7,8,10,0,2] [] [] t175332 = true := by
  decide +kernel
def t175331 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175331_ok : checkTreeNode 11 72 12 [4,1,0,3,6,7,8,10,0,2] [11] [] t175331 = true := by
  decide +kernel
def t175317 : CertTree := (.branch false t201855 [(2,t201856),(4,t201857)])
theorem t175317_ok : checkTreeNode 11 72 12 [3,1,0,10,0,9,8,6,5,2] [] [] t175317 = true := by
  dsimp only [t175317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201855_ok,t201856_ok,t201857_ok]
  decide +kernel
def t175316 : CertTree := (.branch false t201852 [(2,t201853),(4,t201854)])
theorem t175316_ok : checkTreeNode 11 72 12 [3,1,0,9,0,10,8,6,5,2] [] [] t175316 = true := by
  dsimp only [t175316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201852_ok,t201853_ok,t201854_ok]
  decide +kernel
def t175315 : CertTree := (.branch false t201849 [(2,t201850),(3,t201851)])
theorem t175315_ok : checkTreeNode 11 72 12 [3,1,0,0,10,8,9,6,5,2] [] [] t175315 = true := by
  dsimp only [t175315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201849_ok,t201850_ok,t201851_ok]
  decide +kernel
def t175314 : CertTree := (.branch false t201846 [(2,t201847),(4,t201848)])
theorem t175314_ok : checkTreeNode 11 72 12 [3,1,0,10,0,8,9,6,5,2] [] [] t175314 = true := by
  dsimp only [t175314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201846_ok,t201847_ok,t201848_ok]
  decide +kernel
def t175313 : CertTree := (.branch false t201843 [(2,t201844),(3,t201845)])
theorem t175313_ok : checkTreeNode 11 72 12 [3,1,0,0,9,8,10,6,5,2] [] [] t175313 = true := by
  dsimp only [t175313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201843_ok,t201844_ok,t201845_ok]
  decide +kernel
def t175312 : CertTree := (.branch false t201840 [(2,t201841),(6,t201842)])
theorem t175312_ok : checkTreeNode 11 72 12 [3,1,0,10,9,8,0,6,5,2] [] [] t175312 = true := by
  dsimp only [t175312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201840_ok,t201841_ok,t201842_ok]
  decide +kernel
def t175311 : CertTree := (.branch false t201837 [(2,t201838),(4,t201839)])
theorem t175311_ok : checkTreeNode 11 72 12 [3,1,0,9,0,8,10,6,5,2] [] [] t175311 = true := by
  dsimp only [t175311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201837_ok,t201838_ok,t201839_ok]
  decide +kernel
def t175310 : CertTree := (.branch false t201834 [(2,t201835),(6,t201836)])
theorem t175310_ok : checkTreeNode 11 72 12 [3,1,0,9,10,8,0,6,5,2] [] [] t175310 = true := by
  dsimp only [t175310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201834_ok,t201835_ok,t201836_ok]
  decide +kernel
def t175309 : CertTree := (.branch false t201831 [(2,t201832),(3,t201833)])
theorem t175309_ok : checkTreeNode 11 72 12 [3,1,0,0,8,10,9,6,5,2] [] [] t175309 = true := by
  dsimp only [t175309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201831_ok,t201832_ok,t201833_ok]
  decide +kernel
def t175308 : CertTree := (.branch false t201828 [(2,t201829),(5,t201830)])
theorem t175308_ok : checkTreeNode 11 72 12 [3,1,0,10,8,0,9,6,5,2] [] [] t175308 = true := by
  dsimp only [t175308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201828_ok,t201829_ok,t201830_ok]
  decide +kernel
def t175307 : CertTree := (.branch false t201825 [(2,t201826),(3,t201827)])
theorem t175307_ok : checkTreeNode 11 72 12 [3,1,0,0,8,9,10,6,5,2] [] [] t175307 = true := by
  dsimp only [t175307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201825_ok,t201826_ok,t201827_ok]
  decide +kernel
def t175306 : CertTree := (.branch false t201822 [(2,t201823),(6,t201824)])
theorem t175306_ok : checkTreeNode 11 72 12 [3,1,0,10,8,9,0,6,5,2] [] [] t175306 = true := by
  dsimp only [t175306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201822_ok,t201823_ok,t201824_ok]
  decide +kernel
def t175305 : CertTree := (.branch false t201819 [(2,t201820),(5,t201821)])
theorem t175305_ok : checkTreeNode 11 72 12 [3,1,0,9,8,0,10,6,5,2] [] [] t175305 = true := by
  dsimp only [t175305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201819_ok,t201820_ok,t201821_ok]
  decide +kernel
def t175304 : CertTree := (.branch false t201816 [(2,t201817),(6,t201818)])
theorem t175304_ok : checkTreeNode 11 72 12 [3,1,0,9,8,10,0,6,5,2] [] [] t175304 = true := by
  dsimp only [t175304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201816_ok,t201817_ok,t201818_ok]
  decide +kernel
def t175303 : CertTree := (.branch false t201813 [(2,t201814),(4,t201815)])
theorem t175303_ok : checkTreeNode 11 72 12 [3,1,0,8,0,10,9,6,5,2] [] [] t175303 = true := by
  dsimp only [t175303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201813_ok,t201814_ok,t201815_ok]
  decide +kernel
def t175302 : CertTree := (.branch false t201810 [(2,t201811),(5,t201812)])
theorem t175302_ok : checkTreeNode 11 72 12 [3,1,0,8,10,0,9,6,5,2] [] [] t175302 = true := by
  dsimp only [t175302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201810_ok,t201811_ok,t201812_ok]
  decide +kernel
def t175301 : CertTree := (.branch false t201807 [(2,t201808),(4,t201809)])
theorem t175301_ok : checkTreeNode 11 72 12 [3,1,0,8,0,9,10,6,5,2] [] [] t175301 = true := by
  dsimp only [t175301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201807_ok,t201808_ok,t201809_ok]
  decide +kernel
def t175300 : CertTree := (.branch false t201804 [(2,t201805),(6,t201806)])
theorem t175300_ok : checkTreeNode 11 72 12 [3,1,0,8,10,9,0,6,5,2] [] [] t175300 = true := by
  dsimp only [t175300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201804_ok,t201805_ok,t201806_ok]
  decide +kernel
def t175299 : CertTree := (.branch false t201801 [(2,t201802),(5,t201803)])
theorem t175299_ok : checkTreeNode 11 72 12 [3,1,0,8,9,0,10,6,5,2] [] [] t175299 = true := by
  dsimp only [t175299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201801_ok,t201802_ok,t201803_ok]
  decide +kernel
def t175298 : CertTree := (.branch false t201798 [(2,t201799),(6,t201800)])
theorem t175298_ok : checkTreeNode 11 72 12 [3,1,0,8,9,10,0,6,5,2] [] [] t175298 = true := by
  dsimp only [t175298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201798_ok,t201799_ok,t201800_ok]
  decide +kernel
def t140792 : CertTree := (.branch false t175366 [(2,t175367),(5,t175368),(6,t175369)])
theorem t140792_ok : checkTreeNode 11 72 11 [4,1,0,3,6,0,0,7,8,2] [] [] t140792 = true := by
  dsimp only [t140792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175366_ok,t175367_ok,t175368_ok,t175369_ok]
  decide +kernel
def t140791 : CertTree := (.branch false t175363 [(2,t175364),(5,t175365)])
theorem t140791_ok : checkTreeNode 11 72 11 [4,1,0,3,6,0,8,7,10,2] [] [] t140791 = true := by
  dsimp only [t140791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175363_ok,t175364_ok,t175365_ok]
  decide +kernel
def t140790 : CertTree := (.branch false t175360 [(2,t175361),(8,t175362)])
theorem t140790_ok : checkTreeNode 11 72 11 [4,1,0,3,6,10,8,7,0,2] [] [] t140790 = true := by
  dsimp only [t140790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175360_ok,t175361_ok,t175362_ok]
  decide +kernel
def t140789 : CertTree := (.conflictDup 0 3 6 8)
theorem t140789_ok : checkTreeNode 11 72 11 [4,1,10,3,6,0,8,7,0,2] [] [] t140789 = true := by
  decide +kernel
def t140788 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t140788_ok : checkTreeNode 11 72 11 [4,1,0,3,6,0,8,7,0,2] [10] [] t140788 = true := by
  decide +kernel
def t140787 : CertTree := (.conflictDup 3 6 7 9)
theorem t140787_ok : checkTreeNode 11 72 11 [4,1,0,3,6,8,0,7,10,2] [] [] t140787 = true := by
  decide +kernel
def t140786 : CertTree := (.conflictDup 3 6 6 8)
theorem t140786_ok : checkTreeNode 11 72 11 [4,1,0,3,6,8,10,7,0,2] [] [] t140786 = true := by
  decide +kernel
def t140785 : CertTree := (.conflictDup 1 4 4 6)
theorem t140785_ok : checkTreeNode 11 72 11 [4,1,10,3,6,8,0,7,0,2] [] [] t140785 = true := by
  decide +kernel
def t140784 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839441c834518828c2),(1429,p 0xa94940839c20c6)] [])
theorem t140784_ok : checkTreeNode 11 72 11 [4,1,0,3,6,8,0,7,0,2] [10] [] t140784 = true := by
  decide +kernel
def t140783 : CertTree := (.branch false t175356 [(2,t175357),(5,t175358),(7,t175359)])
theorem t140783_ok : checkTreeNode 11 72 11 [4,1,0,3,6,0,7,0,8,2] [] [] t140783 = true := by
  dsimp only [t140783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175356_ok,t175357_ok,t175358_ok,t175359_ok]
  decide +kernel
def t140782 : CertTree := (.branch false t175353 [(2,t175354),(5,t175355)])
theorem t140782_ok : checkTreeNode 11 72 11 [4,1,0,3,6,0,7,8,10,2] [] [] t140782 = true := by
  dsimp only [t140782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175353_ok,t175354_ok,t175355_ok]
  decide +kernel
def t140781 : CertTree := (.branch false t175350 [(2,t175351),(8,t175352)])
theorem t140781_ok : checkTreeNode 11 72 11 [4,1,0,3,6,10,7,8,0,2] [] [] t140781 = true := by
  dsimp only [t140781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175350_ok,t175351_ok,t175352_ok]
  decide +kernel
def t140780 : CertTree := (.conflictDup 0 3 6 8)
theorem t140780_ok : checkTreeNode 11 72 11 [4,1,10,3,6,0,7,8,0,2] [] [] t140780 = true := by
  decide +kernel
def t140779 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t140779_ok : checkTreeNode 11 72 11 [4,1,0,3,6,0,7,8,0,2] [10] [] t140779 = true := by
  decide +kernel
def t140778 : CertTree := (.branch false t175347 [(2,t175348),(7,t175349)])
theorem t140778_ok : checkTreeNode 11 72 11 [4,1,0,3,6,8,7,0,10,2] [] [] t140778 = true := by
  dsimp only [t140778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175347_ok,t175348_ok,t175349_ok]
  decide +kernel
def t140777 : CertTree := (.conflictDup 3 6 6 8)
theorem t140777_ok : checkTreeNode 11 72 11 [4,1,0,3,6,8,7,10,0,2] [] [] t140777 = true := by
  decide +kernel
def t140776 : CertTree := (.conflictDup 0 3 5 7)
theorem t140776_ok : checkTreeNode 11 72 11 [4,1,10,3,6,8,7,0,0,2] [] [] t140776 = true := by
  decide +kernel
def t140775 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t140775_ok : checkTreeNode 11 72 11 [4,1,0,3,6,8,7,0,0,2] [10] [] t140775 = true := by
  decide +kernel
def t140774 : CertTree := (.branch false t175343 [(2,t175344),(6,t175345),(7,t175346)])
theorem t140774_ok : checkTreeNode 11 72 11 [4,1,0,3,6,7,0,0,8,2] [] [] t140774 = true := by
  dsimp only [t140774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175343_ok,t175344_ok,t175345_ok,t175346_ok]
  decide +kernel
def t140773 : CertTree := (.branch false t175340 [(2,t175341),(6,t175342)])
theorem t140773_ok : checkTreeNode 11 72 11 [4,1,0,3,6,7,0,8,10,2] [] [] t140773 = true := by
  dsimp only [t140773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175340_ok,t175341_ok,t175342_ok]
  decide +kernel
def t140772 : CertTree := (.branch false t175337 [(2,t175338),(8,t175339)])
theorem t140772_ok : checkTreeNode 11 72 11 [4,1,0,3,6,7,10,8,0,2] [] [] t140772 = true := by
  dsimp only [t140772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175337_ok,t175338_ok,t175339_ok]
  decide +kernel
def t140771 : CertTree := (.conflictDup 2 4 4 6)
theorem t140771_ok : checkTreeNode 11 72 11 [4,1,10,3,6,7,0,8,0,2] [] [] t140771 = true := by
  decide +kernel
def t140770 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t140770_ok : checkTreeNode 11 72 11 [4,1,0,3,6,7,0,8,0,2] [10] [] t140770 = true := by
  decide +kernel
def t140769 : CertTree := (.branch false t175334 [(2,t175335),(7,t175336)])
theorem t140769_ok : checkTreeNode 11 72 11 [4,1,0,3,6,7,8,0,10,2] [] [] t140769 = true := by
  dsimp only [t140769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175334_ok,t175335_ok,t175336_ok]
  decide +kernel
def t140768 : CertTree := (.branch false t175331 [(2,t175332),(8,t175333)])
theorem t140768_ok : checkTreeNode 11 72 11 [4,1,0,3,6,7,8,10,0,2] [] [] t140768 = true := by
  dsimp only [t140768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175331_ok,t175332_ok,t175333_ok]
  decide +kernel
def t140767 : CertTree := (.conflictDup 0 3 5 7)
theorem t140767_ok : checkTreeNode 11 72 11 [4,1,10,3,6,7,8,0,0,2] [] [] t140767 = true := by
  decide +kernel
def t140766 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t140766_ok : checkTreeNode 11 72 11 [4,1,0,3,6,7,8,0,0,2] [10] [] t140766 = true := by
  decide +kernel
def t140712 : CertTree := (.conflictDup 4 6 6 9)
theorem t140712_ok : checkTreeNode 11 72 11 [3,1,0,0,10,9,8,6,5,2] [] [] t140712 = true := by
  decide +kernel
def t140711 : CertTree := (.advance 7 9 t175317)
theorem t140711_ok : checkTreeNode 11 72 11 [3,1,0,10,0,9,8,6,5,2] [] [] t140711 = true := by
  dsimp only [t140711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175317_ok]
  decide +kernel
def t140710 : CertTree := (.conflictDup 1 3 7 9)
theorem t140710_ok : checkTreeNode 11 72 11 [3,1,10,0,0,9,8,6,5,2] [] [] t140710 = true := by
  decide +kernel
def t140709 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140709_ok : checkTreeNode 11 72 11 [3,1,0,0,0,9,8,6,5,2] [10] [] t140709 = true := by
  decide +kernel
def t140708 : CertTree := (.conflictDup 4 6 6 9)
theorem t140708_ok : checkTreeNode 11 72 11 [3,1,0,0,9,10,8,6,5,2] [] [] t140708 = true := by
  decide +kernel
def t140707 : CertTree := (.conflictDup 3 5 6 9)
theorem t140707_ok : checkTreeNode 11 72 11 [3,1,0,10,9,0,8,6,5,2] [] [] t140707 = true := by
  decide +kernel
def t140706 : CertTree := (.conflictDup 1 3 7 9)
theorem t140706_ok : checkTreeNode 11 72 11 [3,1,10,0,9,0,8,6,5,2] [] [] t140706 = true := by
  decide +kernel
def t140705 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140705_ok : checkTreeNode 11 72 11 [3,1,0,0,9,0,8,6,5,2] [10] [] t140705 = true := by
  decide +kernel
def t140704 : CertTree := (.advance 7 9 t175316)
theorem t140704_ok : checkTreeNode 11 72 11 [3,1,0,9,0,10,8,6,5,2] [] [] t140704 = true := by
  dsimp only [t140704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175316_ok]
  decide +kernel
def t140703 : CertTree := (.conflictDup 3 5 6 9)
theorem t140703_ok : checkTreeNode 11 72 11 [3,1,0,9,10,0,8,6,5,2] [] [] t140703 = true := by
  decide +kernel
def t140702 : CertTree := (.conflictDup 1 3 7 9)
theorem t140702_ok : checkTreeNode 11 72 11 [3,1,10,9,0,0,8,6,5,2] [] [] t140702 = true := by
  decide +kernel
def t140701 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140701_ok : checkTreeNode 11 72 11 [3,1,0,9,0,0,8,6,5,2] [10] [] t140701 = true := by
  decide +kernel
def t140700 : CertTree := (.advance 7 9 t175315)
theorem t140700_ok : checkTreeNode 11 72 11 [3,1,0,0,10,8,9,6,5,2] [] [] t140700 = true := by
  dsimp only [t140700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175315_ok]
  decide +kernel
def t140699 : CertTree := (.advance 7 9 t175314)
theorem t140699_ok : checkTreeNode 11 72 11 [3,1,0,10,0,8,9,6,5,2] [] [] t140699 = true := by
  dsimp only [t140699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175314_ok]
  decide +kernel
def t140698 : CertTree := (.conflictDup 1 3 7 9)
theorem t140698_ok : checkTreeNode 11 72 11 [3,1,10,0,0,8,9,6,5,2] [] [] t140698 = true := by
  decide +kernel
def t140697 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140697_ok : checkTreeNode 11 72 11 [3,1,0,0,0,8,9,6,5,2] [10] [] t140697 = true := by
  decide +kernel
def t140696 : CertTree := (.advance 7 9 t175313)
theorem t140696_ok : checkTreeNode 11 72 11 [3,1,0,0,9,8,10,6,5,2] [] [] t140696 = true := by
  dsimp only [t140696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175313_ok]
  decide +kernel
def t140695 : CertTree := (.advance 7 9 t175312)
theorem t140695_ok : checkTreeNode 11 72 11 [3,1,0,10,9,8,0,6,5,2] [] [] t140695 = true := by
  dsimp only [t140695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175312_ok]
  decide +kernel
def t140694 : CertTree := (.conflictDup 1 3 7 9)
theorem t140694_ok : checkTreeNode 11 72 11 [3,1,10,0,9,8,0,6,5,2] [] [] t140694 = true := by
  decide +kernel
def t140693 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t140693_ok : checkTreeNode 11 72 11 [3,1,0,0,9,8,0,6,5,2] [10] [] t140693 = true := by
  decide +kernel
def t140692 : CertTree := (.advance 7 9 t175311)
theorem t140692_ok : checkTreeNode 11 72 11 [3,1,0,9,0,8,10,6,5,2] [] [] t140692 = true := by
  dsimp only [t140692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175311_ok]
  decide +kernel
def t140691 : CertTree := (.advance 7 9 t175310)
theorem t140691_ok : checkTreeNode 11 72 11 [3,1,0,9,10,8,0,6,5,2] [] [] t140691 = true := by
  dsimp only [t140691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175310_ok]
  decide +kernel
def t140690 : CertTree := (.conflictDup 1 3 7 9)
theorem t140690_ok : checkTreeNode 11 72 11 [3,1,10,9,0,8,0,6,5,2] [] [] t140690 = true := by
  decide +kernel
def t140689 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t140689_ok : checkTreeNode 11 72 11 [3,1,0,9,0,8,0,6,5,2] [10] [] t140689 = true := by
  decide +kernel
def t140688 : CertTree := (.advance 7 9 t175309)
theorem t140688_ok : checkTreeNode 11 72 11 [3,1,0,0,8,10,9,6,5,2] [] [] t140688 = true := by
  dsimp only [t140688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175309_ok]
  decide +kernel
def t140687 : CertTree := (.advance 7 9 t175308)
theorem t140687_ok : checkTreeNode 11 72 11 [3,1,0,10,8,0,9,6,5,2] [] [] t140687 = true := by
  dsimp only [t140687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175308_ok]
  decide +kernel
def t140686 : CertTree := (.conflictDup 1 3 7 9)
theorem t140686_ok : checkTreeNode 11 72 11 [3,1,10,0,8,0,9,6,5,2] [] [] t140686 = true := by
  decide +kernel
def t140685 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140685_ok : checkTreeNode 11 72 11 [3,1,0,0,8,0,9,6,5,2] [10] [] t140685 = true := by
  decide +kernel
def t140684 : CertTree := (.advance 7 9 t175307)
theorem t140684_ok : checkTreeNode 11 72 11 [3,1,0,0,8,9,10,6,5,2] [] [] t140684 = true := by
  dsimp only [t140684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175307_ok]
  decide +kernel
def t140683 : CertTree := (.advance 7 9 t175306)
theorem t140683_ok : checkTreeNode 11 72 11 [3,1,0,10,8,9,0,6,5,2] [] [] t140683 = true := by
  dsimp only [t140683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175306_ok]
  decide +kernel
def t140682 : CertTree := (.conflictDup 1 3 7 9)
theorem t140682_ok : checkTreeNode 11 72 11 [3,1,10,0,8,9,0,6,5,2] [] [] t140682 = true := by
  decide +kernel
def t140681 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t140681_ok : checkTreeNode 11 72 11 [3,1,0,0,8,9,0,6,5,2] [10] [] t140681 = true := by
  decide +kernel
def t140680 : CertTree := (.advance 7 9 t175305)
theorem t140680_ok : checkTreeNode 11 72 11 [3,1,0,9,8,0,10,6,5,2] [] [] t140680 = true := by
  dsimp only [t140680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175305_ok]
  decide +kernel
def t140679 : CertTree := (.advance 7 9 t175304)
theorem t140679_ok : checkTreeNode 11 72 11 [3,1,0,9,8,10,0,6,5,2] [] [] t140679 = true := by
  dsimp only [t140679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175304_ok]
  decide +kernel
def t140678 : CertTree := (.conflictDup 1 3 7 9)
theorem t140678_ok : checkTreeNode 11 72 11 [3,1,10,9,8,0,0,6,5,2] [] [] t140678 = true := by
  decide +kernel
def t140677 : CertTree := (.dual 2 [(1,p 0x44631818c6),(1,p 0x631818c6)] [])
theorem t140677_ok : checkTreeNode 11 72 11 [3,1,0,9,8,0,0,6,5,2] [10] [] t140677 = true := by
  decide +kernel
def t140676 : CertTree := (.advance 7 9 t175303)
theorem t140676_ok : checkTreeNode 11 72 11 [3,1,0,8,0,10,9,6,5,2] [] [] t140676 = true := by
  dsimp only [t140676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175303_ok]
  decide +kernel
def t140675 : CertTree := (.advance 7 9 t175302)
theorem t140675_ok : checkTreeNode 11 72 11 [3,1,0,8,10,0,9,6,5,2] [] [] t140675 = true := by
  dsimp only [t140675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175302_ok]
  decide +kernel
def t140674 : CertTree := (.conflictDup 1 3 7 9)
theorem t140674_ok : checkTreeNode 11 72 11 [3,1,10,8,0,0,9,6,5,2] [] [] t140674 = true := by
  decide +kernel
def t140673 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140673_ok : checkTreeNode 11 72 11 [3,1,0,8,0,0,9,6,5,2] [10] [] t140673 = true := by
  decide +kernel
def t140672 : CertTree := (.advance 7 9 t175301)
theorem t140672_ok : checkTreeNode 11 72 11 [3,1,0,8,0,9,10,6,5,2] [] [] t140672 = true := by
  dsimp only [t140672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175301_ok]
  decide +kernel
def t140671 : CertTree := (.advance 7 9 t175300)
theorem t140671_ok : checkTreeNode 11 72 11 [3,1,0,8,10,9,0,6,5,2] [] [] t140671 = true := by
  dsimp only [t140671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175300_ok]
  decide +kernel
def t140670 : CertTree := (.conflictDup 1 3 7 9)
theorem t140670_ok : checkTreeNode 11 72 11 [3,1,10,8,0,9,0,6,5,2] [] [] t140670 = true := by
  decide +kernel
def t140669 : CertTree := (.dual 5 [(1,p 0x111ce61a294824418818c2),(2,p 0x739c294a)] [])
theorem t140669_ok : checkTreeNode 11 72 11 [3,1,0,8,0,9,0,6,5,2] [10] [] t140669 = true := by
  decide +kernel
def t140668 : CertTree := (.advance 7 9 t175299)
theorem t140668_ok : checkTreeNode 11 72 11 [3,1,0,8,9,0,10,6,5,2] [] [] t140668 = true := by
  dsimp only [t140668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175299_ok]
  decide +kernel
def t140667 : CertTree := (.advance 7 9 t175298)
theorem t140667_ok : checkTreeNode 11 72 11 [3,1,0,8,9,10,0,6,5,2] [] [] t140667 = true := by
  dsimp only [t140667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175298_ok]
  decide +kernel
def t140666 : CertTree := (.conflictDup 1 3 7 9)
theorem t140666_ok : checkTreeNode 11 72 11 [3,1,10,8,9,0,0,6,5,2] [] [] t140666 = true := by
  decide +kernel
def t140665 : CertTree := (.dual 2 [(1,p 0x44631818c6),(1,p 0x631818c6)] [])
theorem t140665_ok : checkTreeNode 11 72 11 [3,1,0,8,9,0,0,6,5,2] [10] [] t140665 = true := by
  decide +kernel
def t101453 : CertTree := (.advance 8 10 t140792)
theorem t101453_ok : checkTreeNode 11 72 10 [4,1,0,3,6,0,0,7,8,2] [] [] t101453 = true := by
  dsimp only [t101453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140792_ok]
  decide +kernel
def t101452 : CertTree := (.branch false t140788 [(2,t140789),(5,t140790),(8,t140791)])
theorem t101452_ok : checkTreeNode 11 72 10 [4,1,0,3,6,0,8,7,0,2] [] [] t101452 = true := by
  dsimp only [t101452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140788_ok,t140789_ok,t140790_ok,t140791_ok]
  decide +kernel
def t101451 : CertTree := (.branch false t140784 [(2,t140785),(6,t140786),(8,t140787)])
theorem t101451_ok : checkTreeNode 11 72 10 [4,1,0,3,6,8,0,7,0,2] [] [] t101451 = true := by
  dsimp only [t101451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140784_ok,t140785_ok,t140786_ok,t140787_ok]
  decide +kernel
def t101450 : CertTree := (.advance 8 10 t140783)
theorem t101450_ok : checkTreeNode 11 72 10 [4,1,0,3,6,0,7,0,8,2] [] [] t101450 = true := by
  dsimp only [t101450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140783_ok]
  decide +kernel
def t101449 : CertTree := (.branch false t140779 [(2,t140780),(5,t140781),(8,t140782)])
theorem t101449_ok : checkTreeNode 11 72 10 [4,1,0,3,6,0,7,8,0,2] [] [] t101449 = true := by
  dsimp only [t101449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140779_ok,t140780_ok,t140781_ok,t140782_ok]
  decide +kernel
def t101448 : CertTree := (.branch false t140775 [(2,t140776),(7,t140777),(8,t140778)])
theorem t101448_ok : checkTreeNode 11 72 10 [4,1,0,3,6,8,7,0,0,2] [] [] t101448 = true := by
  dsimp only [t101448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140775_ok,t140776_ok,t140777_ok,t140778_ok]
  decide +kernel
def t101447 : CertTree := (.advance 8 10 t140774)
theorem t101447_ok : checkTreeNode 11 72 10 [4,1,0,3,6,7,0,0,8,2] [] [] t101447 = true := by
  dsimp only [t101447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140774_ok]
  decide +kernel
def t101446 : CertTree := (.branch false t140770 [(2,t140771),(6,t140772),(8,t140773)])
theorem t101446_ok : checkTreeNode 11 72 10 [4,1,0,3,6,7,0,8,0,2] [] [] t101446 = true := by
  dsimp only [t101446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140770_ok,t140771_ok,t140772_ok,t140773_ok]
  decide +kernel
def t101445 : CertTree := (.branch false t140766 [(2,t140767),(7,t140768),(8,t140769)])
theorem t101445_ok : checkTreeNode 11 72 10 [4,1,0,3,6,7,8,0,0,2] [] [] t101445 = true := by
  dsimp only [t101445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140766_ok,t140767_ok,t140768_ok,t140769_ok]
  decide +kernel
def t101397 : CertTree := (.branch false t140709 [(2,t140710),(3,t140711),(4,t140712)])
theorem t101397_ok : checkTreeNode 11 72 10 [3,1,0,0,0,9,8,6,5,2] [] [] t101397 = true := by
  dsimp only [t101397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140709_ok,t140710_ok,t140711_ok,t140712_ok]
  decide +kernel
def t101396 : CertTree := (.branch false t140705 [(2,t140706),(3,t140707),(5,t140708)])
theorem t101396_ok : checkTreeNode 11 72 10 [3,1,0,0,9,0,8,6,5,2] [] [] t101396 = true := by
  dsimp only [t101396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140705_ok,t140706_ok,t140707_ok,t140708_ok]
  decide +kernel
def t101395 : CertTree := (.branch false t140701 [(2,t140702),(4,t140703),(5,t140704)])
theorem t101395_ok : checkTreeNode 11 72 10 [3,1,0,9,0,0,8,6,5,2] [] [] t101395 = true := by
  dsimp only [t101395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140701_ok,t140702_ok,t140703_ok,t140704_ok]
  decide +kernel
def t101394 : CertTree := (.conflictDup 0 3 7 10)
theorem t101394_ok : checkTreeNode 11 72 10 [3,1,9,0,0,0,8,6,5,2] [] [] t101394 = true := by
  decide +kernel
def t101393 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t101393_ok : checkTreeNode 11 72 10 [3,1,0,0,0,0,8,6,5,2] [9] [] t101393 = true := by
  decide +kernel
def t101392 : CertTree := (.branch false t140697 [(2,t140698),(3,t140699),(4,t140700)])
theorem t101392_ok : checkTreeNode 11 72 10 [3,1,0,0,0,8,9,6,5,2] [] [] t101392 = true := by
  dsimp only [t101392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140697_ok,t140698_ok,t140699_ok,t140700_ok]
  decide +kernel
def t101391 : CertTree := (.branch false t140693 [(2,t140694),(3,t140695),(6,t140696)])
theorem t101391_ok : checkTreeNode 11 72 10 [3,1,0,0,9,8,0,6,5,2] [] [] t101391 = true := by
  dsimp only [t101391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140693_ok,t140694_ok,t140695_ok,t140696_ok]
  decide +kernel
def t101390 : CertTree := (.branch false t140689 [(2,t140690),(4,t140691),(6,t140692)])
theorem t101390_ok : checkTreeNode 11 72 10 [3,1,0,9,0,8,0,6,5,2] [] [] t101390 = true := by
  dsimp only [t101390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140689_ok,t140690_ok,t140691_ok,t140692_ok]
  decide +kernel
def t101389 : CertTree := (.conflictDup 0 3 7 10)
theorem t101389_ok : checkTreeNode 11 72 10 [3,1,9,0,0,8,0,6,5,2] [] [] t101389 = true := by
  decide +kernel
def t101388 : CertTree := (.dual 9 [(1,p 0x2241cc34b1c318818c2),(1,p 0x1e39cc34b1c318818c2),(1,p 0x1e39cc3491c318818c2),(1,p 0x1ce7162108)] [])
theorem t101388_ok : checkTreeNode 11 72 10 [3,1,0,0,0,8,0,6,5,2] [9] [] t101388 = true := by
  decide +kernel
def t101387 : CertTree := (.branch false t140685 [(2,t140686),(3,t140687),(5,t140688)])
theorem t101387_ok : checkTreeNode 11 72 10 [3,1,0,0,8,0,9,6,5,2] [] [] t101387 = true := by
  dsimp only [t101387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140685_ok,t140686_ok,t140687_ok,t140688_ok]
  decide +kernel
def t101386 : CertTree := (.branch false t140681 [(2,t140682),(3,t140683),(6,t140684)])
theorem t101386_ok : checkTreeNode 11 72 10 [3,1,0,0,8,9,0,6,5,2] [] [] t101386 = true := by
  dsimp only [t101386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140681_ok,t140682_ok,t140683_ok,t140684_ok]
  decide +kernel
def t101385 : CertTree := (.branch false t140677 [(2,t140678),(5,t140679),(6,t140680)])
theorem t101385_ok : checkTreeNode 11 72 10 [3,1,0,9,8,0,0,6,5,2] [] [] t101385 = true := by
  dsimp only [t101385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140677_ok,t140678_ok,t140679_ok,t140680_ok]
  decide +kernel
def t101384 : CertTree := (.conflictDup 0 3 7 10)
theorem t101384_ok : checkTreeNode 11 72 10 [3,1,9,0,8,0,0,6,5,2] [] [] t101384 = true := by
  decide +kernel
def t101383 : CertTree := (.dual 3 [(1,p 0x1e78c628b1c318818c2)] [])
theorem t101383_ok : checkTreeNode 11 72 10 [3,1,0,0,8,0,0,6,5,2] [9] [] t101383 = true := by
  decide +kernel
def t101382 : CertTree := (.branch false t140673 [(2,t140674),(4,t140675),(5,t140676)])
theorem t101382_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,9,6,5,2] [] [] t101382 = true := by
  dsimp only [t101382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140673_ok,t140674_ok,t140675_ok,t140676_ok]
  decide +kernel
def t101381 : CertTree := (.branch false t140669 [(2,t140670),(4,t140671),(6,t140672)])
theorem t101381_ok : checkTreeNode 11 72 10 [3,1,0,8,0,9,0,6,5,2] [] [] t101381 = true := by
  dsimp only [t101381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140669_ok,t140670_ok,t140671_ok,t140672_ok]
  decide +kernel
def t101380 : CertTree := (.branch false t140665 [(2,t140666),(5,t140667),(6,t140668)])
theorem t101380_ok : checkTreeNode 11 72 10 [3,1,0,8,9,0,0,6,5,2] [] [] t101380 = true := by
  dsimp only [t101380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140665_ok,t140666_ok,t140667_ok,t140668_ok]
  decide +kernel
def t101379 : CertTree := (.conflictDup 0 3 7 10)
theorem t101379_ok : checkTreeNode 11 72 10 [3,1,9,8,0,0,0,6,5,2] [] [] t101379 = true := by
  decide +kernel
def t101378 : CertTree := (.dual 10 [(1,p 0x2a89e31482c418820c2),(1,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t101378_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,0,6,5,2] [9] [] t101378 = true := by
  decide +kernel
def t62598 : CertTree := (.advance 3 5 t101453)
theorem t62598_ok : checkTreeNode 11 72 9 [4,1,0,3,6,0,0,7,8,2] [] [] t62598 = true := by
  dsimp only [t62598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101453_ok]
  decide +kernel
def t62597 : CertTree := (.advance 3 5 t101452)
theorem t62597_ok : checkTreeNode 11 72 9 [4,1,0,3,6,0,8,7,0,2] [] [] t62597 = true := by
  dsimp only [t62597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101452_ok]
  decide +kernel
def t62596 : CertTree := (.advance 3 5 t101451)
theorem t62596_ok : checkTreeNode 11 72 9 [4,1,0,3,6,8,0,7,0,2] [] [] t62596 = true := by
  dsimp only [t62596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101451_ok]
  decide +kernel
def t62595 : CertTree := (.conflictDup 1 3 3 5)
theorem t62595_ok : checkTreeNode 11 72 9 [4,1,8,3,6,0,0,7,0,2] [] [] t62595 = true := by
  decide +kernel
def t62594 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t62594_ok : checkTreeNode 11 72 9 [4,1,0,3,6,0,0,7,0,2] [8] [] t62594 = true := by
  decide +kernel
def t62593 : CertTree := (.advance 3 5 t101450)
theorem t62593_ok : checkTreeNode 11 72 9 [4,1,0,3,6,0,7,0,8,2] [] [] t62593 = true := by
  dsimp only [t62593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101450_ok]
  decide +kernel
def t62592 : CertTree := (.advance 3 5 t101449)
theorem t62592_ok : checkTreeNode 11 72 9 [4,1,0,3,6,0,7,8,0,2] [] [] t62592 = true := by
  dsimp only [t62592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101449_ok]
  decide +kernel
def t62591 : CertTree := (.advance 3 5 t101448)
theorem t62591_ok : checkTreeNode 11 72 9 [4,1,0,3,6,8,7,0,0,2] [] [] t62591 = true := by
  dsimp only [t62591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101448_ok]
  decide +kernel
def t62590 : CertTree := (.conflictDup 1 3 3 5)
theorem t62590_ok : checkTreeNode 11 72 9 [4,1,8,3,6,0,7,0,0,2] [] [] t62590 = true := by
  decide +kernel
def t62589 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62589_ok : checkTreeNode 11 72 9 [4,1,0,3,6,0,7,0,0,2] [8] [] t62589 = true := by
  decide +kernel
def t62588 : CertTree := (.advance 3 5 t101447)
theorem t62588_ok : checkTreeNode 11 72 9 [4,1,0,3,6,7,0,0,8,2] [] [] t62588 = true := by
  dsimp only [t62588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101447_ok]
  decide +kernel
def t62587 : CertTree := (.advance 3 5 t101446)
theorem t62587_ok : checkTreeNode 11 72 9 [4,1,0,3,6,7,0,8,0,2] [] [] t62587 = true := by
  dsimp only [t62587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101446_ok]
  decide +kernel
def t62586 : CertTree := (.advance 3 5 t101445)
theorem t62586_ok : checkTreeNode 11 72 9 [4,1,0,3,6,7,8,0,0,2] [] [] t62586 = true := by
  dsimp only [t62586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101445_ok]
  decide +kernel
def t62585 : CertTree := (.conflictDup 0 3 4 6)
theorem t62585_ok : checkTreeNode 11 72 9 [4,1,8,3,6,7,0,0,0,2] [] [] t62585 = true := by
  decide +kernel
def t62584 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t62584_ok : checkTreeNode 11 72 9 [4,1,0,3,6,7,0,0,0,2] [8] [] t62584 = true := by
  decide +kernel
def t62534 : CertTree := (.branch false t101393 [(2,t101394),(3,t101395),(4,t101396),(5,t101397)])
theorem t62534_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,8,6,5,2] [] [] t62534 = true := by
  dsimp only [t62534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101393_ok,t101394_ok,t101395_ok,t101396_ok,t101397_ok]
  decide +kernel
def t62533 : CertTree := (.branch false t101388 [(2,t101389),(3,t101390),(4,t101391),(6,t101392)])
theorem t62533_ok : checkTreeNode 11 72 9 [3,1,0,0,0,8,0,6,5,2] [] [] t62533 = true := by
  dsimp only [t62533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101388_ok,t101389_ok,t101390_ok,t101391_ok,t101392_ok]
  decide +kernel
def t62532 : CertTree := (.branch false t101383 [(2,t101384),(3,t101385),(5,t101386),(6,t101387)])
theorem t62532_ok : checkTreeNode 11 72 9 [3,1,0,0,8,0,0,6,5,2] [] [] t62532 = true := by
  dsimp only [t62532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101383_ok,t101384_ok,t101385_ok,t101386_ok,t101387_ok]
  decide +kernel
def t62531 : CertTree := (.branch false t101378 [(2,t101379),(4,t101380),(5,t101381),(6,t101382)])
theorem t62531_ok : checkTreeNode 11 72 9 [3,1,0,8,0,0,0,6,5,2] [] [] t62531 = true := by
  dsimp only [t62531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101378_ok,t101379_ok,t101380_ok,t101381_ok,t101382_ok]
  decide +kernel
def t62530 : CertTree := (.dual 2 [(2,p 0x1ce7162108)] [])
theorem t62530_ok : checkTreeNode 11 72 9 [3,1,8,0,0,0,0,6,5,2] [] [] t62530 = true := by
  decide +kernel
def t62529 : CertTree := (.dual 10000 [(455,p 0x55334d24418820c2),(227,p 0x4d134d24418820c2),(454,p 0x4d134d24418818c2),(1591,p 0x2269a58e18c4),(228,p 0x1e69a48e18c4),(227,p 0x6962108)] [])
theorem t62529_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,0,6,5,2] [8] [] t62529 = true := by
  decide +kernel
def t31963 : CertTree := (.conflictDup 3 5 8 10)
theorem t31963_ok : checkTreeNode 11 72 8 [4,1,0,3,6,0,0,0,7,2] [] [] t31963 = true := by
  decide +kernel
def t31962 : CertTree := (.branch false t62594 [(2,t62595),(5,t62596),(6,t62597),(8,t62598)])
theorem t31962_ok : checkTreeNode 11 72 8 [4,1,0,3,6,0,0,7,0,2] [] [] t31962 = true := by
  dsimp only [t31962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62594_ok,t62595_ok,t62596_ok,t62597_ok,t62598_ok]
  decide +kernel
def t31961 : CertTree := (.branch false t62589 [(2,t62590),(5,t62591),(7,t62592),(8,t62593)])
theorem t31961_ok : checkTreeNode 11 72 8 [4,1,0,3,6,0,7,0,0,2] [] [] t31961 = true := by
  dsimp only [t31961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62589_ok,t62590_ok,t62591_ok,t62592_ok,t62593_ok]
  decide +kernel
def t31960 : CertTree := (.branch false t62584 [(2,t62585),(6,t62586),(7,t62587),(8,t62588)])
theorem t31960_ok : checkTreeNode 11 72 8 [4,1,0,3,6,7,0,0,0,2] [] [] t31960 = true := by
  dsimp only [t31960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62584_ok,t62585_ok,t62586_ok,t62587_ok,t62588_ok]
  decide +kernel
def t31959 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t31959_ok : checkTreeNode 11 72 8 [4,1,7,3,6,0,0,0,0,2] [] [] t31959 = true := by
  decide +kernel
def t31958 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t31958_ok : checkTreeNode 11 72 8 [4,1,0,3,6,0,0,0,0,2] [7] [] t31958 = true := by
  decide +kernel
def t31906 : CertTree := (.branch false t62529 [(2,t62530),(3,t62531),(4,t62532),(5,t62533),(6,t62534)])
theorem t31906_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,0,6,5,2] [] [] t31906 = true := by
  dsimp only [t31906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62529_ok,t62530_ok,t62531_ok,t62532_ok,t62533_ok,t62534_ok]
  decide +kernel
def t13395 : CertTree := (.branch false t31958 [(2,t31959),(5,t31960),(6,t31961),(7,t31962),(8,t31963)])
theorem t13395_ok : checkTreeNode 11 72 7 [4,1,0,3,6,0,0,0,0,2] [] [] t13395 = true := by
  dsimp only [t13395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31958_ok,t31959_ok,t31960_ok,t31961_ok,t31962_ok,t31963_ok]
  decide +kernel
def t13394 : CertTree := (.dual 10000 [(1111,p 0xaaa99e398a18a40a51852882942),(4445,p 0x2689e318c)] [])
theorem t13394_ok : checkTreeNode 11 72 7 [4,1,6,3,0,0,0,0,0,2] [] [] t13394 = true := by
  decide +kernel
def t13393 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t13393_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,0,0,2] [6] [] t13393 = true := by
  decide +kernel
def t13357 : CertTree := (.advance 8 10 t31906)
theorem t13357_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,6,5,2] [] [] t13357 = true := by
  dsimp only [t13357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31906_ok]
  decide +kernel
end Pure11L72
