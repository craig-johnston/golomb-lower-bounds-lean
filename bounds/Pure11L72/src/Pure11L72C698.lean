import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221865 : CertTree := (.conflictDup 1 3 7 10)
theorem t221865_ok : checkTreeNode 11 72 15 [1,3,14,6,12,11,5,8,2,7] [] [] t221865 = true := by
  decide +kernel
def t221864 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221864_ok : checkTreeNode 11 72 15 [1,3,0,6,12,11,5,8,2,7] [14] [] t221864 = true := by
  decide +kernel
def t221863 : CertTree := (.conflictDup 1 3 7 10)
theorem t221863_ok : checkTreeNode 11 72 15 [1,3,14,13,7,5,10,9,2,6] [] [] t221863 = true := by
  decide +kernel
def t221862 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221862_ok : checkTreeNode 11 72 15 [1,3,0,13,7,5,10,9,2,6] [14] [] t221862 = true := by
  decide +kernel
def t211003 : CertTree := (.branch false t221864 [(2,t221865)])
theorem t211003_ok : checkTreeNode 11 72 14 [1,3,0,6,12,11,5,8,2,7] [] [] t211003 = true := by
  dsimp only [t211003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221864_ok,t221865_ok]
  decide +kernel
def t211002 : CertTree := (.conflictDup 1 4 6 10)
theorem t211002_ok : checkTreeNode 11 72 14 [1,3,13,10,12,5,11,7,2,6] [] [] t211002 = true := by
  decide +kernel
def t211001 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211001_ok : checkTreeNode 11 72 14 [1,3,0,10,12,5,11,7,2,6] [13] [] t211001 = true := by
  decide +kernel
def t211000 : CertTree := (.conflictDup 4 6 6 9)
theorem t211000_ok : checkTreeNode 11 72 14 [1,3,0,10,13,5,7,9,2,6] [] [] t211000 = true := by
  decide +kernel
def t210999 : CertTree := (.conflictDup 0 3 7 10)
theorem t210999_ok : checkTreeNode 11 72 14 [1,3,13,10,0,5,7,9,2,6] [] [] t210999 = true := by
  decide +kernel
def t210998 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210998_ok : checkTreeNode 11 72 14 [1,3,0,10,0,5,7,9,2,6] [13] [] t210998 = true := by
  decide +kernel
def t210997 : CertTree := (.branch false t221862 [(2,t221863)])
theorem t210997_ok : checkTreeNode 11 72 14 [1,3,0,13,7,5,10,9,2,6] [] [] t210997 = true := by
  dsimp only [t210997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221862_ok,t221863_ok]
  decide +kernel
def t210996 : CertTree := (.conflictDup 0 3 7 10)
theorem t210996_ok : checkTreeNode 11 72 14 [1,3,13,0,7,5,10,9,2,6] [] [] t210996 = true := by
  decide +kernel
def t210995 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t210995_ok : checkTreeNode 11 72 14 [1,3,0,0,7,5,10,9,2,6] [13] [] t210995 = true := by
  decide +kernel
def t189832 : CertTree := (.advance 6 8 t211003)
theorem t189832_ok : checkTreeNode 11 72 13 [1,3,0,6,12,11,5,8,2,7] [] [] t189832 = true := by
  dsimp only [t189832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211003_ok]
  decide +kernel
def t189831 : CertTree := (.conflictDup 0 4 6 10)
theorem t189831_ok : checkTreeNode 11 72 13 [1,3,12,6,0,11,5,8,2,7] [] [] t189831 = true := by
  decide +kernel
def t189830 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189830_ok : checkTreeNode 11 72 13 [1,3,0,6,0,11,5,8,2,7] [12] [] t189830 = true := by
  decide +kernel
def t189829 : CertTree := (.conflictDup 0 4 7 10)
theorem t189829_ok : checkTreeNode 11 72 13 [1,3,11,6,10,8,5,12,2,7] [] [] t189829 = true := by
  decide +kernel
def t189828 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t189828_ok : checkTreeNode 11 72 13 [1,3,11,6,10,8,5,0,2,7] [12] [] t189828 = true := by
  decide +kernel
def t189827 : CertTree := (.conflictDup 4 6 7 10)
theorem t189827_ok : checkTreeNode 11 72 13 [1,3,0,6,7,12,5,9,2,8] [] [] t189827 = true := by
  decide +kernel
def t189826 : CertTree := (.conflictDup 0 3 6 9)
theorem t189826_ok : checkTreeNode 11 72 13 [1,3,12,6,7,0,5,9,2,8] [] [] t189826 = true := by
  decide +kernel
def t189825 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189825_ok : checkTreeNode 11 72 13 [1,3,0,6,7,0,5,9,2,8] [12] [] t189825 = true := by
  decide +kernel
def t189824 : CertTree := (.branch false t211001 [(2,t211002)])
theorem t189824_ok : checkTreeNode 11 72 13 [1,3,0,10,12,5,11,7,2,6] [] [] t189824 = true := by
  dsimp only [t189824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211001_ok,t211002_ok]
  decide +kernel
def t189823 : CertTree := (.conflictDup 1 3 7 10)
theorem t189823_ok : checkTreeNode 11 72 13 [1,3,12,10,0,5,11,7,2,6] [] [] t189823 = true := by
  decide +kernel
def t189822 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189822_ok : checkTreeNode 11 72 13 [1,3,0,10,0,5,11,7,2,6] [12] [] t189822 = true := by
  decide +kernel
def t189821 : CertTree := (.conflictDup 3 5 6 9)
theorem t189821_ok : checkTreeNode 11 72 13 [1,3,0,10,11,5,12,7,2,6] [] [] t189821 = true := by
  decide +kernel
def t189820 : CertTree := (.conflictDup 1 3 7 10)
theorem t189820_ok : checkTreeNode 11 72 13 [1,3,12,10,11,5,0,7,2,6] [] [] t189820 = true := by
  decide +kernel
def t189819 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t189819_ok : checkTreeNode 11 72 13 [1,3,0,10,11,5,0,7,2,6] [12] [] t189819 = true := by
  decide +kernel
def t189818 : CertTree := (.branch false t210998 [(2,t210999),(4,t211000)])
theorem t189818_ok : checkTreeNode 11 72 13 [1,3,0,10,0,5,7,9,2,6] [] [] t189818 = true := by
  dsimp only [t189818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210998_ok,t210999_ok,t211000_ok]
  decide +kernel
def t189817 : CertTree := (.branch false t210995 [(2,t210996),(3,t210997)])
theorem t189817_ok : checkTreeNode 11 72 13 [1,3,0,0,7,5,10,9,2,6] [] [] t189817 = true := by
  dsimp only [t189817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210995_ok,t210996_ok,t210997_ok]
  decide +kernel
def t189816 : CertTree := (.conflictDup 4 6 7 10)
theorem t189816_ok : checkTreeNode 11 72 13 [1,3,0,7,12,5,10,9,2,6] [] [] t189816 = true := by
  decide +kernel
def t189815 : CertTree := (.conflictDup 2 4 6 8)
theorem t189815_ok : checkTreeNode 11 72 13 [1,3,12,7,0,5,10,9,2,6] [] [] t189815 = true := by
  decide +kernel
def t189814 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189814_ok : checkTreeNode 11 72 13 [1,3,0,7,0,5,10,9,2,6] [12] [] t189814 = true := by
  decide +kernel
def t189813 : CertTree := (.conflictDup 4 6 7 9)
theorem t189813_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,10,12,2,6] [11] [] t189813 = true := by
  decide +kernel
def t189812 : CertTree := (.conflictDup 1 3 5 7)
theorem t189812_ok : checkTreeNode 11 72 13 [1,3,12,7,9,5,10,0,2,6] [11] [] t189812 = true := by
  decide +kernel
def t189811 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189811_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,10,0,2,6] [12,11] [] t189811 = true := by
  decide +kernel
def t159878 : CertTree := (.branch false t189830 [(2,t189831),(4,t189832)])
theorem t159878_ok : checkTreeNode 11 72 12 [1,3,0,6,0,11,5,8,2,7] [] [] t159878 = true := by
  dsimp only [t159878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189830_ok,t189831_ok,t189832_ok]
  decide +kernel
def t159877 : CertTree := (.conflictDup 3 5 7 10)
theorem t159877_ok : checkTreeNode 11 72 12 [1,3,0,6,11,0,5,8,2,7] [] [] t159877 = true := by
  decide +kernel
def t159876 : CertTree := (.conflictDup 2 4 7 10)
theorem t159876_ok : checkTreeNode 11 72 12 [1,3,11,6,0,0,5,8,2,7] [] [] t159876 = true := by
  decide +kernel
def t159875 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t159875_ok : checkTreeNode 11 72 12 [1,3,0,6,0,0,5,8,2,7] [11] [] t159875 = true := by
  decide +kernel
def t159874 : CertTree := (.conflictDup 4 6 7 10)
theorem t159874_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,5,10,2,7] [] [] t159874 = true := by
  decide +kernel
def t159873 : CertTree := (.conflictDup 2 4 6 9)
theorem t159873_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,5,10,2,7] [] [] t159873 = true := by
  decide +kernel
def t159872 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159872_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,5,10,2,7] [11] [] t159872 = true := by
  decide +kernel
def t159871 : CertTree := (.conflictDup 5 7 7 9)
theorem t159871_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,5,11,2,7] [] [] t159871 = true := by
  decide +kernel
def t159870 : CertTree := (.branch false t189828 [(7,t189829)])
theorem t159870_ok : checkTreeNode 11 72 12 [1,3,11,6,10,8,5,0,2,7] [] [] t159870 = true := by
  dsimp only [t159870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189828_ok,t189829_ok]
  decide +kernel
def t159869 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t159869_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,5,0,2,7] [11] [] t159869 = true := by
  decide +kernel
def t159868 : CertTree := (.conflictDup 4 6 7 10)
theorem t159868_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,5,10,2,7] [] [] t159868 = true := by
  decide +kernel
def t159867 : CertTree := (.conflictDup 2 4 6 9)
theorem t159867_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,5,10,2,7] [] [] t159867 = true := by
  decide +kernel
def t159866 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159866_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,5,10,2,7] [11] [] t159866 = true := by
  decide +kernel
def t159865 : CertTree := (.conflictDup 4 6 6 9)
theorem t159865_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,5,11,2,7] [] [] t159865 = true := by
  decide +kernel
def t159864 : CertTree := (.conflictDup 0 3 5 7)
theorem t159864_ok : checkTreeNode 11 72 12 [1,3,11,6,8,10,5,0,2,7] [] [] t159864 = true := by
  decide +kernel
def t159863 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t159863_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,5,0,2,7] [11] [] t159863 = true := by
  decide +kernel
def t159862 : CertTree := (.conflictDup 4 7 7 10)
theorem t159862_ok : checkTreeNode 11 72 12 [1,3,0,6,9,7,5,11,2,8] [] [] t159862 = true := by
  decide +kernel
def t159861 : CertTree := (.conflictDup 0 4 4 7)
theorem t159861_ok : checkTreeNode 11 72 12 [1,3,11,6,9,7,5,0,2,8] [] [] t159861 = true := by
  decide +kernel
def t159860 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159860_ok : checkTreeNode 11 72 12 [1,3,0,6,9,7,5,0,2,8] [11] [] t159860 = true := by
  decide +kernel
def t159859 : CertTree := (.branch false t189825 [(2,t189826),(5,t189827)])
theorem t159859_ok : checkTreeNode 11 72 12 [1,3,0,6,7,0,5,9,2,8] [] [] t159859 = true := by
  dsimp only [t159859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189825_ok,t189826_ok,t189827_ok]
  decide +kernel
def t159858 : CertTree := (.conflictDup 4 7 7 10)
theorem t159858_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,5,11,2,8] [] [] t159858 = true := by
  decide +kernel
def t159857 : CertTree := (.conflictDup 1 3 5 7)
theorem t159857_ok : checkTreeNode 11 72 12 [1,3,11,6,7,9,5,0,2,8] [] [] t159857 = true := by
  decide +kernel
def t159856 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t159856_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,5,0,2,8] [11] [] t159856 = true := by
  decide +kernel
def t159855 : CertTree := (.branch false t189822 [(2,t189823),(4,t189824)])
theorem t159855_ok : checkTreeNode 11 72 12 [1,3,0,10,0,5,11,7,2,6] [] [] t159855 = true := by
  dsimp only [t159855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189822_ok,t189823_ok,t189824_ok]
  decide +kernel
def t159854 : CertTree := (.branch false t189819 [(2,t189820),(6,t189821)])
theorem t159854_ok : checkTreeNode 11 72 12 [1,3,0,10,11,5,0,7,2,6] [] [] t159854 = true := by
  dsimp only [t159854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189819_ok,t189820_ok,t189821_ok]
  decide +kernel
def t159853 : CertTree := (.conflictDup 0 3 7 10)
theorem t159853_ok : checkTreeNode 11 72 12 [1,3,11,10,0,5,0,7,2,6] [] [] t159853 = true := by
  decide +kernel
def t159852 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t159852_ok : checkTreeNode 11 72 12 [1,3,0,10,0,5,0,7,2,6] [11] [] t159852 = true := by
  decide +kernel
def t159851 : CertTree := (.advance 5 7 t189818)
theorem t159851_ok : checkTreeNode 11 72 12 [1,3,0,10,0,5,7,9,2,6] [] [] t159851 = true := by
  dsimp only [t159851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189818_ok]
  decide +kernel
def t159850 : CertTree := (.conflictDup 3 5 7 10)
theorem t159850_ok : checkTreeNode 11 72 12 [1,3,0,10,9,5,7,11,2,6] [] [] t159850 = true := by
  decide +kernel
def t159849 : CertTree := (.conflictDup 2 4 4 7)
theorem t159849_ok : checkTreeNode 11 72 12 [1,3,11,10,9,5,7,0,2,6] [] [] t159849 = true := by
  decide +kernel
def t159848 : CertTree := (.dual 9999 [(833,p 0x54a41c4a0c24418820c2),(1667,p 0x4a101c318818c2)] [])
theorem t159848_ok : checkTreeNode 11 72 12 [1,3,0,10,9,5,7,0,2,6] [11] [] t159848 = true := by
  decide +kernel
def t159847 : CertTree := (.conflictDup 3 5 7 10)
theorem t159847_ok : checkTreeNode 11 72 12 [1,3,0,9,10,5,7,11,2,6] [] [] t159847 = true := by
  decide +kernel
def t159846 : CertTree := (.conflictDup 0 3 4 6)
theorem t159846_ok : checkTreeNode 11 72 12 [1,3,11,9,10,5,7,0,2,6] [] [] t159846 = true := by
  decide +kernel
def t159845 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t159845_ok : checkTreeNode 11 72 12 [1,3,0,9,10,5,7,0,2,6] [11] [] t159845 = true := by
  decide +kernel
def t159844 : CertTree := (.conflictDup 2 4 7 10)
theorem t159844_ok : checkTreeNode 11 72 12 [1,3,10,9,0,5,7,11,2,6] [] [] t159844 = true := by
  decide +kernel
def t159843 : CertTree := (.conflictDup 0 4 4 7)
theorem t159843_ok : checkTreeNode 11 72 12 [1,3,10,9,11,5,7,0,2,6] [] [] t159843 = true := by
  decide +kernel
def t159842 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e3948),(1428,p 0x294a)] [])
theorem t159842_ok : checkTreeNode 11 72 12 [1,3,10,9,0,5,7,0,2,6] [11] [] t159842 = true := by
  decide +kernel
def t159841 : CertTree := (.advance 4 6 t189817)
theorem t159841_ok : checkTreeNode 11 72 12 [1,3,0,0,7,5,10,9,2,6] [] [] t159841 = true := by
  dsimp only [t159841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189817_ok]
  decide +kernel
def t159840 : CertTree := (.conflictDup 3 6 6 9)
theorem t159840_ok : checkTreeNode 11 72 12 [1,3,0,10,7,5,9,11,2,6] [] [] t159840 = true := by
  decide +kernel
def t159839 : CertTree := (.conflictDup 1 3 5 7)
theorem t159839_ok : checkTreeNode 11 72 12 [1,3,11,10,7,5,9,0,2,6] [] [] t159839 = true := by
  decide +kernel
def t159838 : CertTree := (.dual 4 [(1,p 0x4a101c318818c2),(1,p 0x942018c6)] [])
theorem t159838_ok : checkTreeNode 11 72 12 [1,3,0,10,7,5,9,0,2,6] [11] [] t159838 = true := by
  decide +kernel
def t159837 : CertTree := (.conflictDup 3 6 6 8)
theorem t159837_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,10,11,2,6] [] [] t159837 = true := by
  decide +kernel
def t159836 : CertTree := (.conflictDup 0 3 5 7)
theorem t159836_ok : checkTreeNode 11 72 12 [1,3,11,9,7,5,10,0,2,6] [] [] t159836 = true := by
  decide +kernel
def t159835 : CertTree := (.dual 4 [(1,p 0x4a101c318818c2),(1,p 0x942018c6)] [])
theorem t159835_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,10,0,2,6] [11] [] t159835 = true := by
  decide +kernel
def t159834 : CertTree := (.conflictDup 2 4 7 10)
theorem t159834_ok : checkTreeNode 11 72 12 [1,3,10,9,7,5,0,11,2,6] [] [] t159834 = true := by
  decide +kernel
def t159833 : CertTree := (.conflictDup 3 5 5 7)
theorem t159833_ok : checkTreeNode 11 72 12 [1,3,10,9,7,5,11,0,2,6] [] [] t159833 = true := by
  decide +kernel
def t159832 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t159832_ok : checkTreeNode 11 72 12 [1,3,10,9,7,5,0,0,2,6] [11] [] t159832 = true := by
  decide +kernel
def t159831 : CertTree := (.branch false t189814 [(2,t189815),(4,t189816)])
theorem t159831_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,10,9,2,6] [] [] t159831 = true := by
  dsimp only [t159831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189814_ok,t189815_ok,t189816_ok]
  decide +kernel
def t159830 : CertTree := (.conflictDup 3 5 7 10)
theorem t159830_ok : checkTreeNode 11 72 12 [1,3,0,7,11,5,9,10,2,6] [] [] t159830 = true := by
  decide +kernel
def t159829 : CertTree := (.conflictDup 2 4 7 10)
theorem t159829_ok : checkTreeNode 11 72 12 [1,3,11,7,0,5,9,10,2,6] [] [] t159829 = true := by
  decide +kernel
def t159828 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159828_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,9,10,2,6] [11] [] t159828 = true := by
  decide +kernel
def t159827 : CertTree := (.conflictDup 3 6 6 9)
theorem t159827_ok : checkTreeNode 11 72 12 [1,3,0,7,10,5,9,11,2,6] [] [] t159827 = true := by
  decide +kernel
def t159826 : CertTree := (.conflictDup 1 3 5 7)
theorem t159826_ok : checkTreeNode 11 72 12 [1,3,11,7,10,5,9,0,2,6] [] [] t159826 = true := by
  decide +kernel
def t159825 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t159825_ok : checkTreeNode 11 72 12 [1,3,0,7,10,5,9,0,2,6] [11] [] t159825 = true := by
  decide +kernel
def t159824 : CertTree := (.conflictDup 3 6 6 8)
theorem t159824_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,11,10,2,6] [] [] t159824 = true := by
  decide +kernel
def t159823 : CertTree := (.conflictDup 2 4 7 10)
theorem t159823_ok : checkTreeNode 11 72 12 [1,3,11,7,9,5,0,10,2,6] [] [] t159823 = true := by
  decide +kernel
def t159822 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t159822_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,0,10,2,6] [11] [] t159822 = true := by
  decide +kernel
def t159821 : CertTree := (.conflictDup 3 6 6 8)
theorem t159821_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,10,11,2,6] [] [] t159821 = true := by
  decide +kernel
def t159820 : CertTree := (.conflictDup 0 3 5 7)
theorem t159820_ok : checkTreeNode 11 72 12 [1,3,11,7,9,5,10,0,2,6] [] [] t159820 = true := by
  decide +kernel
def t159819 : CertTree := (.branch false t189811 [(2,t189812),(7,t189813)])
theorem t159819_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,10,0,2,6] [11] [] t159819 = true := by
  dsimp only [t159819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189811_ok,t189812_ok,t189813_ok]
  decide +kernel
def t159818 : CertTree := (.conflictDup 1 4 7 10)
theorem t159818_ok : checkTreeNode 11 72 12 [1,3,9,7,0,5,10,11,2,6] [] [] t159818 = true := by
  decide +kernel
def t159817 : CertTree := (.conflictDup 2 4 4 6)
theorem t159817_ok : checkTreeNode 11 72 12 [1,3,9,7,11,5,10,0,2,6] [] [] t159817 = true := by
  decide +kernel
def t159816 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t159816_ok : checkTreeNode 11 72 12 [1,3,9,7,0,5,10,0,2,6] [11] [] t159816 = true := by
  decide +kernel
def t123528 : CertTree := (.branch false t159875 [(2,t159876),(4,t159877),(5,t159878)])
theorem t123528_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,5,8,2,7] [] [] t123528 = true := by
  dsimp only [t123528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159875_ok,t159876_ok,t159877_ok,t159878_ok]
  decide +kernel
def t123527 : CertTree := (.branch false t159872 [(2,t159873),(4,t159874)])
theorem t123527_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,5,10,2,7] [] [] t123527 = true := by
  dsimp only [t123527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159872_ok,t159873_ok,t159874_ok]
  decide +kernel
def t123526 : CertTree := (.branch false t159869 [(2,t159870),(7,t159871)])
theorem t123526_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,5,0,2,7] [] [] t123526 = true := by
  dsimp only [t123526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159869_ok,t159870_ok,t159871_ok]
  decide +kernel
def t123525 : CertTree := (.conflictDup 1 3 5 7)
theorem t123525_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,5,0,2,7] [] [] t123525 = true := by
  decide +kernel
def t123524 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t123524_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,5,0,2,7] [10] [] t123524 = true := by
  decide +kernel
def t123523 : CertTree := (.branch false t159866 [(2,t159867),(5,t159868)])
theorem t123523_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,5,10,2,7] [] [] t123523 = true := by
  dsimp only [t123523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159866_ok,t159867_ok,t159868_ok]
  decide +kernel
def t123522 : CertTree := (.branch false t159863 [(2,t159864),(7,t159865)])
theorem t123522_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,5,0,2,7] [] [] t123522 = true := by
  dsimp only [t123522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159863_ok,t159864_ok,t159865_ok]
  decide +kernel
def t123521 : CertTree := (.conflictDup 0 3 3 5)
theorem t123521_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,5,0,2,7] [] [] t123521 = true := by
  decide +kernel
def t123520 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t123520_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,5,0,2,7] [10] [] t123520 = true := by
  decide +kernel
def t123519 : CertTree := (.branch false t159860 [(2,t159861),(7,t159862)])
theorem t123519_ok : checkTreeNode 11 72 11 [1,3,0,6,9,7,5,0,2,8] [] [] t123519 = true := by
  dsimp only [t123519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159860_ok,t159861_ok,t159862_ok]
  decide +kernel
def t123518 : CertTree := (.conflictDup 3 6 7 10)
theorem t123518_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,5,10,2,9] [] [] t123518 = true := by
  decide +kernel
def t123517 : CertTree := (.conflictDup 0 4 4 7)
theorem t123517_ok : checkTreeNode 11 72 11 [1,3,10,6,8,7,5,0,2,9] [] [] t123517 = true := by
  decide +kernel
def t123516 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t123516_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,5,0,2,9] [10] [] t123516 = true := by
  decide +kernel
def t123515 : CertTree := (.advance 7 9 t159859)
theorem t123515_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,5,9,2,8] [] [] t123515 = true := by
  dsimp only [t123515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159859_ok]
  decide +kernel
def t123514 : CertTree := (.branch false t159856 [(2,t159857),(7,t159858)])
theorem t123514_ok : checkTreeNode 11 72 11 [1,3,0,6,7,9,5,0,2,8] [] [] t123514 = true := by
  dsimp only [t123514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159856_ok,t159857_ok,t159858_ok]
  decide +kernel
def t123513 : CertTree := (.conflictDup 5 7 7 10)
theorem t123513_ok : checkTreeNode 11 72 11 [1,3,0,0,0,5,10,7,2,6] [] [] t123513 = true := by
  decide +kernel
def t123512 : CertTree := (.conflictDup 4 6 7 10)
theorem t123512_ok : checkTreeNode 11 72 11 [1,3,0,0,10,5,0,7,2,6] [] [] t123512 = true := by
  decide +kernel
def t123511 : CertTree := (.branch false t159852 [(2,t159853),(4,t159854),(6,t159855)])
theorem t123511_ok : checkTreeNode 11 72 11 [1,3,0,10,0,5,0,7,2,6] [] [] t123511 = true := by
  dsimp only [t123511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159852_ok,t159853_ok,t159854_ok,t159855_ok]
  decide +kernel
def t123510 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t123510_ok : checkTreeNode 11 72 11 [1,3,10,0,0,5,0,7,2,6] [] [] t123510 = true := by
  decide +kernel
def t123509 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t123509_ok : checkTreeNode 11 72 11 [1,3,0,0,0,5,0,7,2,6] [10] [] t123509 = true := by
  decide +kernel
def t123508 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t123508_ok : checkTreeNode 11 72 11 [1,3,0,0,10,5,7,9,2,6] [] [] t123508 = true := by
  decide +kernel
def t123507 : CertTree := (.advance 7 9 t159851)
theorem t123507_ok : checkTreeNode 11 72 11 [1,3,0,10,0,5,7,9,2,6] [] [] t123507 = true := by
  dsimp only [t123507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159851_ok]
  decide +kernel
def t123506 : CertTree := (.dual 4 [(1,p 0x6922106),(2,p 0x162108)] [])
theorem t123506_ok : checkTreeNode 11 72 11 [1,3,10,0,0,5,7,9,2,6] [] [] t123506 = true := by
  decide +kernel
def t123505 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t123505_ok : checkTreeNode 11 72 11 [1,3,0,0,0,5,7,9,2,6] [10] [] t123505 = true := by
  decide +kernel
def t123504 : CertTree := (.conflictDup 5 7 7 9)
theorem t123504_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,7,10,2,6] [] [] t123504 = true := by
  decide +kernel
def t123503 : CertTree := (.branch false t159848 [(2,t159849),(7,t159850)])
theorem t123503_ok : checkTreeNode 11 72 11 [1,3,0,10,9,5,7,0,2,6] [] [] t123503 = true := by
  dsimp only [t123503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159848_ok,t159849_ok,t159850_ok]
  decide +kernel
def t123502 : CertTree := (.conflictDup 0 3 4 6)
theorem t123502_ok : checkTreeNode 11 72 11 [1,3,10,0,9,5,7,0,2,6] [] [] t123502 = true := by
  decide +kernel
def t123501 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t123501_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,7,0,2,6] [10] [] t123501 = true := by
  decide +kernel
def t123500 : CertTree := (.conflictDup 5 7 7 9)
theorem t123500_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,7,10,2,6] [] [] t123500 = true := by
  decide +kernel
def t123499 : CertTree := (.branch false t159845 [(2,t159846),(7,t159847)])
theorem t123499_ok : checkTreeNode 11 72 11 [1,3,0,9,10,5,7,0,2,6] [] [] t123499 = true := by
  dsimp only [t123499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159845_ok,t159846_ok,t159847_ok]
  decide +kernel
def t123498 : CertTree := (.branch false t159842 [(4,t159843),(7,t159844)])
theorem t123498_ok : checkTreeNode 11 72 11 [1,3,10,9,0,5,7,0,2,6] [] [] t123498 = true := by
  dsimp only [t123498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159842_ok,t159843_ok,t159844_ok]
  decide +kernel
def t123497 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t123497_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,7,0,2,6] [10] [] t123497 = true := by
  decide +kernel
def t123496 : CertTree := (.advance 7 9 t159841)
theorem t123496_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,10,9,2,6] [] [] t123496 = true := by
  dsimp only [t123496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159841_ok]
  decide +kernel
def t123495 : CertTree := (.conflictDup 3 5 7 10)
theorem t123495_ok : checkTreeNode 11 72 11 [1,3,0,10,7,5,0,9,2,6] [] [] t123495 = true := by
  decide +kernel
def t123494 : CertTree := (.dual 10000 [(3333,p 0x3c73982908),(3334,p 0x739c2108)] [])
theorem t123494_ok : checkTreeNode 11 72 11 [1,3,10,0,7,5,0,9,2,6] [] [] t123494 = true := by
  decide +kernel
def t123493 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t123493_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,0,9,2,6] [10] [] t123493 = true := by
  decide +kernel
def t123492 : CertTree := (.conflictDup 4 6 7 9)
theorem t123492_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,9,10,2,6] [] [] t123492 = true := by
  decide +kernel
def t123491 : CertTree := (.branch false t159838 [(2,t159839),(7,t159840)])
theorem t123491_ok : checkTreeNode 11 72 11 [1,3,0,10,7,5,9,0,2,6] [] [] t123491 = true := by
  dsimp only [t123491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159838_ok,t159839_ok,t159840_ok]
  decide +kernel
def t123490 : CertTree := (.conflictDup 0 3 5 7)
theorem t123490_ok : checkTreeNode 11 72 11 [1,3,10,0,7,5,9,0,2,6] [] [] t123490 = true := by
  decide +kernel
def t123489 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t123489_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,9,0,2,6] [10] [] t123489 = true := by
  decide +kernel
def t123488 : CertTree := (.conflictDup 4 6 7 9)
theorem t123488_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,10,2,6] [] [] t123488 = true := by
  decide +kernel
def t123487 : CertTree := (.branch false t159835 [(2,t159836),(7,t159837)])
theorem t123487_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,10,0,2,6] [] [] t123487 = true := by
  dsimp only [t123487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159835_ok,t159836_ok,t159837_ok]
  decide +kernel
def t123486 : CertTree := (.branch false t159832 [(6,t159833),(7,t159834)])
theorem t123486_ok : checkTreeNode 11 72 11 [1,3,10,9,7,5,0,0,2,6] [] [] t123486 = true := by
  dsimp only [t123486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159832_ok,t159833_ok,t159834_ok]
  decide +kernel
def t123485 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x133c739818c6)] [])
theorem t123485_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,0,2,6] [10] [] t123485 = true := by
  decide +kernel
def t123484 : CertTree := (.advance 7 9 t159831)
theorem t123484_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,10,9,2,6] [] [] t123484 = true := by
  dsimp only [t123484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159831_ok]
  decide +kernel
def t123483 : CertTree := (.conflictDup 3 5 7 10)
theorem t123483_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,0,9,2,6] [] [] t123483 = true := by
  decide +kernel
def t123482 : CertTree := (.conflictDup 2 4 7 10)
theorem t123482_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,0,9,2,6] [] [] t123482 = true := by
  decide +kernel
def t123481 : CertTree := (.dual 10 [(1,p 0x1520e61e31482c418820c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123481_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,0,9,2,6] [10] [] t123481 = true := by
  decide +kernel
def t123480 : CertTree := (.branch false t159828 [(2,t159829),(4,t159830)])
theorem t123480_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,9,10,2,6] [] [] t123480 = true := by
  dsimp only [t123480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159828_ok,t159829_ok,t159830_ok]
  decide +kernel
def t123479 : CertTree := (.branch false t159825 [(2,t159826),(7,t159827)])
theorem t123479_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,9,0,2,6] [] [] t123479 = true := by
  dsimp only [t123479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159825_ok,t159826_ok,t159827_ok]
  decide +kernel
def t123478 : CertTree := (.conflictDup 0 3 5 7)
theorem t123478_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,9,0,2,6] [] [] t123478 = true := by
  decide +kernel
def t123477 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t123477_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,9,0,2,6] [10] [] t123477 = true := by
  decide +kernel
def t123476 : CertTree := (.branch false t159822 [(2,t159823),(6,t159824)])
theorem t123476_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,10,2,6] [] [] t123476 = true := by
  dsimp only [t123476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159822_ok,t159823_ok,t159824_ok]
  decide +kernel
def t123475 : CertTree := (.branch false t159819 [(2,t159820),(7,t159821)])
theorem t123475_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,10,0,2,6] [] [] t123475 = true := by
  dsimp only [t123475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159819_ok,t159820_ok,t159821_ok]
  decide +kernel
def t123474 : CertTree := (.conflictDup 0 3 4 6)
theorem t123474_ok : checkTreeNode 11 72 11 [1,3,10,7,9,5,0,0,2,6] [] [] t123474 = true := by
  decide +kernel
def t123473 : CertTree := (.dual 6 [(1,p 0x154c839839ca24418820c2)] [])
theorem t123473_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,0,2,6] [10] [] t123473 = true := by
  decide +kernel
def t123472 : CertTree := (.conflictDup 1 3 7 9)
theorem t123472_ok : checkTreeNode 11 72 11 [1,3,9,7,0,5,0,10,2,6] [] [] t123472 = true := by
  decide +kernel
def t123471 : CertTree := (.branch false t159816 [(4,t159817),(7,t159818)])
theorem t123471_ok : checkTreeNode 11 72 11 [1,3,9,7,0,5,10,0,2,6] [] [] t123471 = true := by
  dsimp only [t123471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159816_ok,t159817_ok,t159818_ok]
  decide +kernel
def t123470 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t123470_ok : checkTreeNode 11 72 11 [1,3,9,7,10,5,0,0,2,6] [] [] t123470 = true := by
  decide +kernel
def t123469 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t123469_ok : checkTreeNode 11 72 11 [1,3,9,7,0,5,0,0,2,6] [10] [] t123469 = true := by
  decide +kernel
def t84793 : CertTree := (.advance 7 9 t123528)
theorem t84793_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,5,8,2,7] [] [] t84793 = true := by
  dsimp only [t84793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123528_ok]
  decide +kernel
def t84792 : CertTree := (.branch false t123524 [(2,t123525),(4,t123526),(7,t123527)])
theorem t84792_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,5,0,2,7] [] [] t84792 = true := by
  dsimp only [t84792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123524_ok,t123525_ok,t123526_ok,t123527_ok]
  decide +kernel
def t84791 : CertTree := (.branch false t123520 [(2,t123521),(5,t123522),(7,t123523)])
theorem t84791_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,5,0,2,7] [] [] t84791 = true := by
  dsimp only [t84791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123520_ok,t123521_ok,t123522_ok,t123523_ok]
  decide +kernel
def t84790 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t84790_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,5,9,2,8] [] [] t84790 = true := by
  decide +kernel
def t84789 : CertTree := (.advance 8 10 t123519)
theorem t84789_ok : checkTreeNode 11 72 10 [1,3,0,6,9,7,5,0,2,8] [] [] t84789 = true := by
  dsimp only [t84789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123519_ok]
  decide +kernel
def t84788 : CertTree := (.conflictDup 1 3 5 7)
theorem t84788_ok : checkTreeNode 11 72 10 [1,3,9,6,0,7,5,0,2,8] [] [] t84788 = true := by
  decide +kernel
def t84787 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t84787_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,5,0,2,8] [9] [] t84787 = true := by
  decide +kernel
def t84786 : CertTree := (.branch false t123516 [(2,t123517),(7,t123518)])
theorem t84786_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,5,0,2,9] [] [] t84786 = true := by
  dsimp only [t84786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123516_ok,t123517_ok,t123518_ok]
  decide +kernel
def t84785 : CertTree := (.conflictDup 3 5 6 8)
theorem t84785_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,5,9,2,0] [] [] t84785 = true := by
  decide +kernel
def t84784 : CertTree := (.conflictDup 1 3 5 7)
theorem t84784_ok : checkTreeNode 11 72 10 [1,3,9,6,8,7,5,0,2,0] [] [] t84784 = true := by
  decide +kernel
def t84783 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t84783_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,5,0,2,0] [9] [] t84783 = true := by
  decide +kernel
def t84782 : CertTree := (.advance 8 10 t123515)
theorem t84782_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,5,9,2,8] [] [] t84782 = true := by
  dsimp only [t84782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123515_ok]
  decide +kernel
def t84781 : CertTree := (.advance 8 10 t123514)
theorem t84781_ok : checkTreeNode 11 72 10 [1,3,0,6,7,9,5,0,2,8] [] [] t84781 = true := by
  dsimp only [t84781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123514_ok]
  decide +kernel
def t84780 : CertTree := (.conflictDup 0 3 3 5)
theorem t84780_ok : checkTreeNode 11 72 10 [1,3,9,6,7,0,5,0,2,8] [] [] t84780 = true := by
  decide +kernel
def t84779 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t84779_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,5,0,2,8] [9] [] t84779 = true := by
  decide +kernel
def t84778 : CertTree := (.branch false t123509 [(2,t123510),(3,t123511),(4,t123512),(6,t123513)])
theorem t84778_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,0,7,2,6] [] [] t84778 = true := by
  dsimp only [t84778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123509_ok,t123510_ok,t123511_ok,t123512_ok,t123513_ok]
  decide +kernel
def t84777 : CertTree := (.branch false t123505 [(2,t123506),(3,t123507),(4,t123508)])
theorem t84777_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,7,9,2,6] [] [] t84777 = true := by
  dsimp only [t84777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123505_ok,t123506_ok,t123507_ok,t123508_ok]
  decide +kernel
def t84776 : CertTree := (.branch false t123501 [(2,t123502),(3,t123503),(7,t123504)])
theorem t84776_ok : checkTreeNode 11 72 10 [1,3,0,0,9,5,7,0,2,6] [] [] t84776 = true := by
  dsimp only [t84776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123501_ok,t123502_ok,t123503_ok,t123504_ok]
  decide +kernel
def t84775 : CertTree := (.branch false t123497 [(2,t123498),(4,t123499),(7,t123500)])
theorem t84775_ok : checkTreeNode 11 72 10 [1,3,0,9,0,5,7,0,2,6] [] [] t84775 = true := by
  dsimp only [t84775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123497_ok,t123498_ok,t123499_ok,t123500_ok]
  decide +kernel
def t84774 : CertTree := (.conflictDup 1 3 5 7)
theorem t84774_ok : checkTreeNode 11 72 10 [1,3,9,0,0,5,7,0,2,6] [] [] t84774 = true := by
  decide +kernel
def t84773 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t84773_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,7,0,2,6] [9] [] t84773 = true := by
  decide +kernel
def t84772 : CertTree := (.branch false t123493 [(2,t123494),(3,t123495),(6,t123496)])
theorem t84772_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,9,2,6] [] [] t84772 = true := by
  dsimp only [t84772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123493_ok,t123494_ok,t123495_ok,t123496_ok]
  decide +kernel
def t84771 : CertTree := (.branch false t123489 [(2,t123490),(3,t123491),(7,t123492)])
theorem t84771_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,9,0,2,6] [] [] t84771 = true := by
  dsimp only [t84771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123489_ok,t123490_ok,t123491_ok,t123492_ok]
  decide +kernel
def t84770 : CertTree := (.branch false t123485 [(2,t123486),(6,t123487),(7,t123488)])
theorem t84770_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,0,0,2,6] [] [] t84770 = true := by
  dsimp only [t84770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123485_ok,t123486_ok,t123487_ok,t123488_ok]
  decide +kernel
def t84769 : CertTree := (.conflictDup 1 3 4 6)
theorem t84769_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,0,0,2,6] [] [] t84769 = true := by
  decide +kernel
def t84768 : CertTree := (.dual 10005 [(556,p 0x55528e614728f34618830c2),(555,p 0x54f1ce60e728d1c318818c2),(556,p 0x2a78e730b1c318818c2)] [])
theorem t84768_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,0,2,6] [9] [] t84768 = true := by
  decide +kernel
def t84767 : CertTree := (.branch false t123481 [(2,t123482),(4,t123483),(6,t123484)])
theorem t84767_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,9,2,6] [] [] t84767 = true := by
  dsimp only [t84767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123481_ok,t123482_ok,t123483_ok,t123484_ok]
  decide +kernel
def t84766 : CertTree := (.branch false t123477 [(2,t123478),(4,t123479),(7,t123480)])
theorem t84766_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,9,0,2,6] [] [] t84766 = true := by
  dsimp only [t84766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123477_ok,t123478_ok,t123479_ok,t123480_ok]
  decide +kernel
def t84765 : CertTree := (.branch false t123473 [(2,t123474),(6,t123475),(7,t123476)])
theorem t84765_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,0,0,2,6] [] [] t84765 = true := by
  dsimp only [t84765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123473_ok,t123474_ok,t123475_ok,t123476_ok]
  decide +kernel
def t84764 : CertTree := (.branch false t123469 [(4,t123470),(6,t123471),(7,t123472)])
theorem t84764_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,0,0,2,6] [] [] t84764 = true := by
  dsimp only [t84764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123469_ok,t123470_ok,t123471_ok,t123472_ok]
  decide +kernel
def t84763 : CertTree := (.dual 10 [(1,p 0x55520e61e31482c418820c2),(1,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84763_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,0,2,6] [9] [] t84763 = true := by
  decide +kernel
def t50703 : CertTree := (.advance 8 10 t84793)
theorem t50703_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,5,8,2,7] [] [] t50703 = true := by
  dsimp only [t50703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84793_ok]
  decide +kernel
def t50702 : CertTree := (.advance 8 10 t84792)
theorem t50702_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,5,0,2,7] [] [] t50702 = true := by
  dsimp only [t50702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84792_ok]
  decide +kernel
def t50701 : CertTree := (.advance 8 10 t84791)
theorem t50701_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,5,0,2,7] [] [] t50701 = true := by
  dsimp only [t50701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84791_ok]
  decide +kernel
def t50700 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t50700_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,5,0,2,7] [] [] t50700 = true := by
  decide +kernel
def t50699 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t50699_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,5,0,2,7] [8] [] t50699 = true := by
  decide +kernel
def t50698 : CertTree := (.dual 4 [(1,p 0x796294824318818c2),(2,p 0x1a294a)] [])
theorem t50698_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,5,7,2,8] [] [] t50698 = true := by
  decide +kernel
def t50697 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t50697_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,5,7,2,0] [] [] t50697 = true := by
  decide +kernel
def t50696 : CertTree := (.conflictDup 3 5 6 9)
theorem t50696_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,5,7,2,0] [] [] t50696 = true := by
  decide +kernel
def t50695 : CertTree := (.conflictDup 2 4 6 9)
theorem t50695_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,5,7,2,0] [] [] t50695 = true := by
  decide +kernel
def t50694 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t50694_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,5,7,2,0] [8] [] t50694 = true := by
  decide +kernel
def t50693 : CertTree := (.branch false t84787 [(2,t84788),(4,t84789),(7,t84790)])
theorem t50693_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,5,0,2,8] [] [] t50693 = true := by
  dsimp only [t50693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84787_ok,t84788_ok,t84789_ok,t84790_ok]
  decide +kernel
def t50692 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t50692_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,5,8,2,0] [] [] t50692 = true := by
  decide +kernel
def t50691 : CertTree := (.branch false t84783 [(2,t84784),(7,t84785),(9,t84786)])
theorem t50691_ok : checkTreeNode 11 72 9 [1,3,0,6,8,7,5,0,2,0] [] [] t50691 = true := by
  dsimp only [t50691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84783_ok,t84784_ok,t84785_ok,t84786_ok]
  decide +kernel
def t50690 : CertTree := (.conflictDup 0 3 5 7)
theorem t50690_ok : checkTreeNode 11 72 9 [1,3,8,6,0,7,5,0,2,0] [] [] t50690 = true := by
  decide +kernel
def t50689 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t50689_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,5,0,2,0] [8] [] t50689 = true := by
  decide +kernel
def t50688 : CertTree := (.branch false t84779 [(2,t84780),(5,t84781),(7,t84782)])
theorem t50688_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,5,0,2,8] [] [] t50688 = true := by
  dsimp only [t50688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84779_ok,t84780_ok,t84781_ok,t84782_ok]
  decide +kernel
def t50687 : CertTree := (.conflictDup 3 5 6 8)
theorem t50687_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,5,8,2,0] [] [] t50687 = true := by
  decide +kernel
def t50686 : CertTree := (.conflictDup 3 5 5 7)
theorem t50686_ok : checkTreeNode 11 72 9 [1,3,0,6,7,8,5,0,2,0] [] [] t50686 = true := by
  decide +kernel
def t50685 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c98e62873103986),(1153,p 0x1529492a4a0e4463143188),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t50685_ok : checkTreeNode 11 72 9 [1,3,8,6,7,0,5,0,2,0] [] [] t50685 = true := by
  decide +kernel
def t50684 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50684_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,5,0,2,0] [8] [] t50684 = true := by
  decide +kernel
def t50683 : CertTree := (.conflictDup 0 3 8 10)
theorem t50683_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,5,0,2,8] [] [] t50683 = true := by
  decide +kernel
def t50682 : CertTree := (.conflictDup 0 3 7 9)
theorem t50682_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,5,8,2,0] [] [] t50682 = true := by
  decide +kernel
def t50681 : CertTree := (.dual 10004 [(417,p 0xa94a495290712830941478e41862083102),(1666,p 0xa94a4894202108),(2500,p 0xa94a4884202108)] [])
theorem t50681_ok : checkTreeNode 11 72 9 [1,3,6,0,7,8,5,0,2,0] [] [] t50681 = true := by
  decide +kernel
def t50680 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50680_ok : checkTreeNode 11 72 9 [1,3,6,8,7,0,5,0,2,0] [] [] t50680 = true := by
  decide +kernel
def t50679 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t50679_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,5,0,2,0] [8] [] t50679 = true := by
  decide +kernel
def t50678 : CertTree := (.advance 7 9 t84778)
theorem t50678_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,0,7,2,6] [] [] t50678 = true := by
  dsimp only [t50678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84778_ok]
  decide +kernel
def t50677 : CertTree := (.branch false t84773 [(2,t84774),(3,t84775),(4,t84776),(7,t84777)])
theorem t50677_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,7,0,2,6] [] [] t50677 = true := by
  dsimp only [t50677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84773_ok,t84774_ok,t84775_ok,t84776_ok,t84777_ok]
  decide +kernel
def t50676 : CertTree := (.branch false t84768 [(2,t84769),(3,t84770),(6,t84771),(7,t84772)])
theorem t50676_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,0,0,2,6] [] [] t50676 = true := by
  dsimp only [t50676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84768_ok,t84769_ok,t84770_ok,t84771_ok,t84772_ok]
  decide +kernel
def t50675 : CertTree := (.branch false t84763 [(2,t84764),(4,t84765),(6,t84766),(7,t84767)])
theorem t50675_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,0,0,2,6] [] [] t50675 = true := by
  dsimp only [t50675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84763_ok,t84764_ok,t84765_ok,t84766_ok,t84767_ok]
  decide +kernel
def t25976 : CertTree := (.branch false t50699 [(2,t50700),(4,t50701),(5,t50702),(7,t50703)])
theorem t25976_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,5,0,2,7] [] [] t25976 = true := by
  dsimp only [t25976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50699_ok,t50700_ok,t50701_ok,t50702_ok,t50703_ok]
  decide +kernel
def t25975 : CertTree := (.branch false t50694 [(2,t50695),(4,t50696),(5,t50697),(9,t50698)])
theorem t25975_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,5,7,2,0] [] [] t25975 = true := by
  dsimp only [t25975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50694_ok,t50695_ok,t50696_ok,t50697_ok,t50698_ok]
  decide +kernel
def t25974 : CertTree := (.branch false t50689 [(2,t50690),(4,t50691),(7,t50692),(9,t50693)])
theorem t25974_ok : checkTreeNode 11 72 8 [1,3,0,6,0,7,5,0,2,0] [] [] t25974 = true := by
  dsimp only [t25974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50689_ok,t50690_ok,t50691_ok,t50692_ok,t50693_ok]
  decide +kernel
def t25973 : CertTree := (.branch false t50684 [(2,t50685),(5,t50686),(7,t50687),(9,t50688)])
theorem t25973_ok : checkTreeNode 11 72 8 [1,3,0,6,7,0,5,0,2,0] [] [] t25973 = true := by
  dsimp only [t25973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50684_ok,t50685_ok,t50686_ok,t50687_ok,t50688_ok]
  decide +kernel
def t25972 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t25972_ok : checkTreeNode 11 72 8 [1,3,7,6,0,0,5,0,2,0] [] [] t25972 = true := by
  decide +kernel
def t25971 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t25971_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,5,0,2,0] [7] [] t25971 = true := by
  decide +kernel
def t25970 : CertTree := (.conflictDup 1 3 8 10)
theorem t25970_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,5,0,2,7] [] [] t25970 = true := by
  decide +kernel
def t25969 : CertTree := (.conflictDup 1 3 7 9)
theorem t25969_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,5,7,2,0] [] [] t25969 = true := by
  decide +kernel
def t25968 : CertTree := (.dual 10002 [(455,p 0x1529492a520e25061e58841842082102),(909,p 0xa94a49325071e58841842082102),(1363,p 0x2a529225081a2108),(1818,p 0x152949162108)] [])
theorem t25968_ok : checkTreeNode 11 72 8 [1,3,6,0,0,7,5,0,2,0] [] [] t25968 = true := by
  decide +kernel
def t25967 : CertTree := (.branch false t50679 [(3,t50680),(5,t50681),(7,t50682),(9,t50683)])
theorem t25967_ok : checkTreeNode 11 72 8 [1,3,6,0,7,0,5,0,2,0] [] [] t25967 = true := by
  dsimp only [t25967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50679_ok,t50680_ok,t50681_ok,t50682_ok,t50683_ok]
  decide +kernel
def t25966 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t25966_ok : checkTreeNode 11 72 8 [1,3,6,7,0,0,5,0,2,0] [] [] t25966 = true := by
  decide +kernel
def t25965 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa278c41852082902),(2,p 0x2a529254a41c89e68a41842082102),(2,p 0xa94a48a42079a2908),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t25965_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,5,0,2,0] [7] [] t25965 = true := by
  decide +kernel
def t25964 : CertTree := (.advance 8 10 t50678)
theorem t25964_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,7,2,6] [] [] t25964 = true := by
  dsimp only [t25964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50678_ok]
  decide +kernel
def t25963 : CertTree := (.advance 8 10 t50677)
theorem t25963_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,7,0,2,6] [] [] t25963 = true := by
  dsimp only [t25963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50677_ok]
  decide +kernel
def t25962 : CertTree := (.advance 8 10 t50676)
theorem t25962_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,0,0,2,6] [] [] t25962 = true := by
  dsimp only [t25962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50676_ok]
  decide +kernel
def t25961 : CertTree := (.advance 8 10 t50675)
theorem t25961_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,0,0,2,6] [] [] t25961 = true := by
  dsimp only [t25961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50675_ok]
  decide +kernel
def t25960 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t25960_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,0,0,2,6] [] [] t25960 = true := by
  decide +kernel
def t25959 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t25959_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,0,2,6] [7] [] t25959 = true := by
  decide +kernel
def t10528 : CertTree := (.branch false t25971 [(2,t25972),(4,t25973),(5,t25974),(7,t25975),(9,t25976)])
theorem t10528_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,5,0,2,0] [] [] t10528 = true := by
  dsimp only [t10528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25971_ok,t25972_ok,t25973_ok,t25974_ok,t25975_ok,t25976_ok]
  decide +kernel
def t10527 : CertTree := (.branch false t25965 [(3,t25966),(4,t25967),(5,t25968),(7,t25969),(9,t25970)])
theorem t10527_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,5,0,2,0] [] [] t10527 = true := by
  dsimp only [t10527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25965_ok,t25966_ok,t25967_ok,t25968_ok,t25969_ok,t25970_ok]
  decide +kernel
def t10526 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t10526_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,0,2,0] [6] [] t10526 = true := by
  decide +kernel
def t10525 : CertTree := (.branch false t25959 [(2,t25960),(3,t25961),(4,t25962),(6,t25963),(7,t25964)])
theorem t10525_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,0,2,6] [] [] t10525 = true := by
  dsimp only [t10525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25959_ok,t25960_ok,t25961_ok,t25962_ok,t25963_ok,t25964_ok]
  decide +kernel
end Pure11L72
