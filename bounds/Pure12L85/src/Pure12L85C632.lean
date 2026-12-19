import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t179633 : CertTree := (.conflictDup 6 8 8 10)
theorem t179633_ok : checkTreeNode 12 85 13 [2,1,0,9,8,7,12,4,10,6,5] [] [] t179633 = true := by
  decide +kernel
def t179632 : CertTree := (.conflictDup 2 4 8 11)
theorem t179632_ok : checkTreeNode 12 85 13 [2,1,12,9,8,7,0,4,10,6,5] [] [] t179632 = true := by
  decide +kernel
def t179631 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179631_ok : checkTreeNode 12 85 13 [2,1,0,9,8,7,0,4,10,6,5] [12] [] t179631 = true := by
  decide +kernel
def t179630 : CertTree := (.conflictDup 5 7 8 11)
theorem t179630_ok : checkTreeNode 12 85 13 [2,1,0,7,8,9,12,4,10,6,5] [] [] t179630 = true := by
  decide +kernel
def t179629 : CertTree := (.conflictDup 1 4 7 10)
theorem t179629_ok : checkTreeNode 12 85 13 [2,1,12,7,8,9,0,4,10,6,5] [] [] t179629 = true := by
  decide +kernel
def t179628 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179628_ok : checkTreeNode 12 85 13 [2,1,0,7,8,9,0,4,10,6,5] [12] [] t179628 = true := by
  decide +kernel
def t147267 : CertTree := (.branch false t179631 [(2,t179632),(6,t179633)])
theorem t147267_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,0,4,10,6,5] [] [] t147267 = true := by
  dsimp only [t147267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179631_ok,t179632_ok,t179633_ok]
  decide +kernel
def t147266 : CertTree := (.branch false t179628 [(2,t179629),(6,t179630)])
theorem t147266_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,0,4,10,6,5] [] [] t147266 = true := by
  dsimp only [t147266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179628_ok,t179629_ok,t179630_ok]
  decide +kernel
def t107906 : CertTree := (.conflictDup 4 6 8 10)
theorem t107906_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,8,4,10,6,5] [] [] t107906 = true := by
  decide +kernel
def t107905 : CertTree := (.conflictDup 3 5 5 8)
theorem t107905_ok : checkTreeNode 12 85 11 [2,1,0,10,9,7,8,4,0,6,5] [] [] t107905 = true := by
  decide +kernel
def t107904 : CertTree := (.conflictDup 1 3 9 11)
theorem t107904_ok : checkTreeNode 12 85 11 [2,1,10,0,9,7,8,4,0,6,5] [] [] t107904 = true := by
  decide +kernel
def t107903 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107903_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,8,4,0,6,5] [10] [] t107903 = true := by
  decide +kernel
def t107902 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107902_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,8,4,10,6,5] [] [] t107902 = true := by
  decide +kernel
def t107901 : CertTree := (.conflictDup 3 5 5 8)
theorem t107901_ok : checkTreeNode 12 85 11 [2,1,0,9,10,7,8,4,0,6,5] [] [] t107901 = true := by
  decide +kernel
def t107900 : CertTree := (.conflictDup 1 3 9 11)
theorem t107900_ok : checkTreeNode 12 85 11 [2,1,10,9,0,7,8,4,0,6,5] [] [] t107900 = true := by
  decide +kernel
def t107899 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107899_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,8,4,0,6,5] [10] [] t107899 = true := by
  decide +kernel
def t107898 : CertTree := (.conflictDup 5 7 8 10)
theorem t107898_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,9,4,10,6,5] [] [] t107898 = true := by
  decide +kernel
def t107897 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107897_ok : checkTreeNode 12 85 11 [2,1,0,10,8,7,9,4,0,6,5] [] [] t107897 = true := by
  decide +kernel
def t107896 : CertTree := (.conflictDup 1 3 9 11)
theorem t107896_ok : checkTreeNode 12 85 11 [2,1,10,0,8,7,9,4,0,6,5] [] [] t107896 = true := by
  decide +kernel
def t107895 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107895_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,9,4,0,6,5] [10] [] t107895 = true := by
  decide +kernel
def t107894 : CertTree := (.advance 9 11 t147267)
theorem t107894_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,0,4,10,6,5] [] [] t107894 = true := by
  dsimp only [t107894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147267_ok]
  decide +kernel
def t107893 : CertTree := (.conflictDup 3 5 5 7)
theorem t107893_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,10,4,0,6,5] [] [] t107893 = true := by
  decide +kernel
def t107892 : CertTree := (.conflictDup 1 3 9 11)
theorem t107892_ok : checkTreeNode 12 85 11 [2,1,10,9,8,7,0,4,0,6,5] [] [] t107892 = true := by
  decide +kernel
def t107891 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107891_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,0,4,0,6,5] [10] [] t107891 = true := by
  decide +kernel
def t107890 : CertTree := (.conflictDup 5 7 8 10)
theorem t107890_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,9,4,10,6,5] [] [] t107890 = true := by
  decide +kernel
def t107889 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107889_ok : checkTreeNode 12 85 11 [2,1,0,8,10,7,9,4,0,6,5] [] [] t107889 = true := by
  decide +kernel
def t107888 : CertTree := (.conflictDup 1 3 9 11)
theorem t107888_ok : checkTreeNode 12 85 11 [2,1,10,8,0,7,9,4,0,6,5] [] [] t107888 = true := by
  decide +kernel
def t107887 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107887_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,9,4,0,6,5] [10] [] t107887 = true := by
  decide +kernel
def t107886 : CertTree := (.conflictDup 4 6 8 10)
theorem t107886_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,0,4,10,6,5] [] [] t107886 = true := by
  decide +kernel
def t107885 : CertTree := (.conflictDup 3 5 5 7)
theorem t107885_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,10,4,0,6,5] [] [] t107885 = true := by
  decide +kernel
def t107884 : CertTree := (.conflictDup 1 3 9 11)
theorem t107884_ok : checkTreeNode 12 85 11 [2,1,10,8,9,7,0,4,0,6,5] [] [] t107884 = true := by
  decide +kernel
def t107883 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107883_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,0,4,0,6,5] [10] [] t107883 = true := by
  decide +kernel
def t107882 : CertTree := (.conflictDup 5 8 8 11)
theorem t107882_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,8,4,10,6,5] [] [] t107882 = true := by
  decide +kernel
def t107881 : CertTree := (.conflictDup 3 5 5 7)
theorem t107881_ok : checkTreeNode 12 85 11 [2,1,0,10,7,9,8,4,0,6,5] [] [] t107881 = true := by
  decide +kernel
def t107880 : CertTree := (.conflictDup 1 3 9 11)
theorem t107880_ok : checkTreeNode 12 85 11 [2,1,10,0,7,9,8,4,0,6,5] [] [] t107880 = true := by
  decide +kernel
def t107879 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107879_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,8,4,0,6,5] [10] [] t107879 = true := by
  decide +kernel
def t107878 : CertTree := (.conflictDup 5 8 8 11)
theorem t107878_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,9,4,10,6,5] [] [] t107878 = true := by
  decide +kernel
def t107877 : CertTree := (.conflictDup 3 5 5 7)
theorem t107877_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,9,4,0,6,5] [] [] t107877 = true := by
  decide +kernel
def t107876 : CertTree := (.conflictDup 1 3 9 11)
theorem t107876_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,9,4,0,6,5] [] [] t107876 = true := by
  decide +kernel
def t107875 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107875_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,9,4,0,6,5] [10] [] t107875 = true := by
  decide +kernel
def t107874 : CertTree := (.conflictDup 3 5 8 10)
theorem t107874_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,4,10,6,5] [] [] t107874 = true := by
  decide +kernel
def t107873 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107873_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,10,4,0,6,5] [] [] t107873 = true := by
  decide +kernel
def t107872 : CertTree := (.conflictDup 1 3 9 11)
theorem t107872_ok : checkTreeNode 12 85 11 [2,1,10,9,7,8,0,4,0,6,5] [] [] t107872 = true := by
  decide +kernel
def t107871 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107871_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,4,0,6,5] [10] [] t107871 = true := by
  decide +kernel
def t107870 : CertTree := (.conflictDup 4 6 8 10)
theorem t107870_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,0,4,10,6,5] [] [] t107870 = true := by
  decide +kernel
def t107869 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107869_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,10,4,0,6,5] [] [] t107869 = true := by
  decide +kernel
def t107868 : CertTree := (.conflictDup 1 3 9 11)
theorem t107868_ok : checkTreeNode 12 85 11 [2,1,10,8,7,9,0,4,0,6,5] [] [] t107868 = true := by
  decide +kernel
def t107867 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107867_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,0,4,0,6,5] [10] [] t107867 = true := by
  decide +kernel
def t107866 : CertTree := (.conflictDup 5 8 8 11)
theorem t107866_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,8,4,10,6,5] [] [] t107866 = true := by
  decide +kernel
def t107865 : CertTree := (.conflictDup 3 5 5 7)
theorem t107865_ok : checkTreeNode 12 85 11 [2,1,0,7,10,9,8,4,0,6,5] [] [] t107865 = true := by
  decide +kernel
def t107864 : CertTree := (.conflictDup 1 3 9 11)
theorem t107864_ok : checkTreeNode 12 85 11 [2,1,10,7,0,9,8,4,0,6,5] [] [] t107864 = true := by
  decide +kernel
def t107863 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107863_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,8,4,0,6,5] [10] [] t107863 = true := by
  decide +kernel
def t107862 : CertTree := (.conflictDup 5 8 8 11)
theorem t107862_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,9,4,10,6,5] [] [] t107862 = true := by
  decide +kernel
def t107861 : CertTree := (.conflictDup 3 5 5 7)
theorem t107861_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,9,4,0,6,5] [] [] t107861 = true := by
  decide +kernel
def t107860 : CertTree := (.conflictDup 1 3 9 11)
theorem t107860_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,9,4,0,6,5] [] [] t107860 = true := by
  decide +kernel
def t107859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107859_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,9,4,0,6,5] [10] [] t107859 = true := by
  decide +kernel
def t107858 : CertTree := (.conflictDup 3 5 8 10)
theorem t107858_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,0,4,10,6,5] [] [] t107858 = true := by
  decide +kernel
def t107857 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107857_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,10,4,0,6,5] [] [] t107857 = true := by
  decide +kernel
def t107856 : CertTree := (.conflictDup 1 3 9 11)
theorem t107856_ok : checkTreeNode 12 85 11 [2,1,10,7,9,8,0,4,0,6,5] [] [] t107856 = true := by
  decide +kernel
def t107855 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107855_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,0,4,0,6,5] [10] [] t107855 = true := by
  decide +kernel
def t107854 : CertTree := (.advance 9 11 t147266)
theorem t107854_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,0,4,10,6,5] [] [] t107854 = true := by
  dsimp only [t107854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147266_ok]
  decide +kernel
def t107853 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107853_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,10,4,0,6,5] [] [] t107853 = true := by
  decide +kernel
def t107852 : CertTree := (.conflictDup 1 3 9 11)
theorem t107852_ok : checkTreeNode 12 85 11 [2,1,10,7,8,9,0,4,0,6,5] [] [] t107852 = true := by
  decide +kernel
def t107851 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107851_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,0,4,0,6,5] [10] [] t107851 = true := by
  decide +kernel
def t69900 : CertTree := (.conflictDup 5 7 8 10)
theorem t69900_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,4,9,6,5] [] [] t69900 = true := by
  decide +kernel
def t69899 : CertTree := (.branch false t107903 [(2,t107904),(3,t107905),(8,t107906)])
theorem t69899_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,8,4,0,6,5] [] [] t69899 = true := by
  dsimp only [t69899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107903_ok,t107904_ok,t107905_ok,t107906_ok]
  decide +kernel
def t69898 : CertTree := (.branch false t107899 [(2,t107900),(4,t107901),(8,t107902)])
theorem t69898_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,8,4,0,6,5] [] [] t69898 = true := by
  dsimp only [t69898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107899_ok,t107900_ok,t107901_ok,t107902_ok]
  decide +kernel
def t69897 : CertTree := (.conflictDup 0 3 6 8)
theorem t69897_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,8,4,0,6,5] [] [] t69897 = true := by
  decide +kernel
def t69896 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t69896_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,4,0,6,5] [9] [] t69896 = true := by
  decide +kernel
def t69895 : CertTree := (.conflictDup 4 6 8 10)
theorem t69895_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,4,9,6,5] [] [] t69895 = true := by
  decide +kernel
def t69894 : CertTree := (.branch false t107895 [(2,t107896),(3,t107897),(8,t107898)])
theorem t69894_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,9,4,0,6,5] [] [] t69894 = true := by
  dsimp only [t69894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107895_ok,t107896_ok,t107897_ok,t107898_ok]
  decide +kernel
def t69893 : CertTree := (.branch false t107891 [(2,t107892),(6,t107893),(8,t107894)])
theorem t69893_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,0,4,0,6,5] [] [] t69893 = true := by
  dsimp only [t69893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107891_ok,t107892_ok,t107893_ok,t107894_ok]
  decide +kernel
def t69892 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t69892_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,0,4,0,6,5] [] [] t69892 = true := by
  decide +kernel
def t69891 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69891_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,4,0,6,5] [9] [] t69891 = true := by
  decide +kernel
def t69890 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t69890_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,4,9,6,5] [] [] t69890 = true := by
  decide +kernel
def t69889 : CertTree := (.branch false t107887 [(2,t107888),(4,t107889),(8,t107890)])
theorem t69889_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,9,4,0,6,5] [] [] t69889 = true := by
  dsimp only [t69889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107887_ok,t107888_ok,t107889_ok,t107890_ok]
  decide +kernel
def t69888 : CertTree := (.branch false t107883 [(2,t107884),(6,t107885),(8,t107886)])
theorem t69888_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,0,4,0,6,5] [] [] t69888 = true := by
  dsimp only [t69888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107883_ok,t107884_ok,t107885_ok,t107886_ok]
  decide +kernel
def t69887 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t69887_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,0,4,0,6,5] [] [] t69887 = true := by
  decide +kernel
def t69886 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69886_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,4,0,6,5] [9] [] t69886 = true := by
  decide +kernel
def t69885 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69885_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,4,9,6,5] [] [] t69885 = true := by
  decide +kernel
def t69884 : CertTree := (.branch false t107879 [(2,t107880),(3,t107881),(8,t107882)])
theorem t69884_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,8,4,0,6,5] [] [] t69884 = true := by
  dsimp only [t69884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107879_ok,t107880_ok,t107881_ok,t107882_ok]
  decide +kernel
def t69883 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69883_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,8,4,0,6,5] [] [] t69883 = true := by
  decide +kernel
def t69882 : CertTree := (.conflictDup 0 3 6 8)
theorem t69882_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,8,4,0,6,5] [] [] t69882 = true := by
  decide +kernel
def t69881 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69881_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,4,0,6,5] [9] [] t69881 = true := by
  decide +kernel
def t69880 : CertTree := (.conflictDup 4 6 8 10)
theorem t69880_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,4,9,6,5] [] [] t69880 = true := by
  decide +kernel
def t69879 : CertTree := (.branch false t107875 [(2,t107876),(3,t107877),(8,t107878)])
theorem t69879_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,9,4,0,6,5] [] [] t69879 = true := by
  dsimp only [t69879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107875_ok,t107876_ok,t107877_ok,t107878_ok]
  decide +kernel
def t69878 : CertTree := (.branch false t107871 [(2,t107872),(6,t107873),(8,t107874)])
theorem t69878_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,0,4,0,6,5] [] [] t69878 = true := by
  dsimp only [t69878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107871_ok,t107872_ok,t107873_ok,t107874_ok]
  decide +kernel
def t69877 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t69877_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,0,4,0,6,5] [] [] t69877 = true := by
  decide +kernel
def t69876 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69876_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,4,0,6,5] [9] [] t69876 = true := by
  decide +kernel
def t69875 : CertTree := (.conflictDup 3 5 8 10)
theorem t69875_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,4,9,6,5] [] [] t69875 = true := by
  decide +kernel
def t69874 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69874_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,9,4,0,6,5] [] [] t69874 = true := by
  decide +kernel
def t69873 : CertTree := (.branch false t107867 [(2,t107868),(6,t107869),(8,t107870)])
theorem t69873_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,0,4,0,6,5] [] [] t69873 = true := by
  dsimp only [t69873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107867_ok,t107868_ok,t107869_ok,t107870_ok]
  decide +kernel
def t69872 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t69872_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,0,4,0,6,5] [] [] t69872 = true := by
  decide +kernel
def t69871 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t69871_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,4,0,6,5] [9] [] t69871 = true := by
  decide +kernel
def t69870 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t69870_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,4,9,6,5] [] [] t69870 = true := by
  decide +kernel
def t69869 : CertTree := (.branch false t107863 [(2,t107864),(4,t107865),(8,t107866)])
theorem t69869_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,8,4,0,6,5] [] [] t69869 = true := by
  dsimp only [t69869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107863_ok,t107864_ok,t107865_ok,t107866_ok]
  decide +kernel
def t69868 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69868_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,8,4,0,6,5] [] [] t69868 = true := by
  decide +kernel
def t69867 : CertTree := (.conflictDup 0 3 6 8)
theorem t69867_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,8,4,0,6,5] [] [] t69867 = true := by
  decide +kernel
def t69866 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t69866_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,4,0,6,5] [9] [] t69866 = true := by
  decide +kernel
def t69865 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t69865_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,4,9,6,5] [] [] t69865 = true := by
  decide +kernel
def t69864 : CertTree := (.branch false t107859 [(2,t107860),(4,t107861),(8,t107862)])
theorem t69864_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,9,4,0,6,5] [] [] t69864 = true := by
  dsimp only [t69864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107859_ok,t107860_ok,t107861_ok,t107862_ok]
  decide +kernel
def t69863 : CertTree := (.branch false t107855 [(2,t107856),(6,t107857),(8,t107858)])
theorem t69863_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,0,4,0,6,5] [] [] t69863 = true := by
  dsimp only [t69863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107855_ok,t107856_ok,t107857_ok,t107858_ok]
  decide +kernel
def t69862 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t69862_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,0,4,0,6,5] [] [] t69862 = true := by
  decide +kernel
def t69861 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69861_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,4,0,6,5] [9] [] t69861 = true := by
  decide +kernel
def t69860 : CertTree := (.conflictDup 3 5 8 10)
theorem t69860_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,0,4,9,6,5] [] [] t69860 = true := by
  decide +kernel
def t69859 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69859_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,9,4,0,6,5] [] [] t69859 = true := by
  decide +kernel
def t69858 : CertTree := (.branch false t107851 [(2,t107852),(6,t107853),(8,t107854)])
theorem t69858_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,0,4,0,6,5] [] [] t69858 = true := by
  dsimp only [t69858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107851_ok,t107852_ok,t107853_ok,t107854_ok]
  decide +kernel
def t69857 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t69857_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,0,4,0,6,5] [] [] t69857 = true := by
  decide +kernel
def t69856 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t69856_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,0,4,0,6,5] [9] [] t69856 = true := by
  decide +kernel
def t37461 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37461_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,4,8,6,5] [] [] t37461 = true := by
  decide +kernel
def t37460 : CertTree := (.branch false t69896 [(2,t69897),(3,t69898),(4,t69899),(8,t69900)])
theorem t37460_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,4,0,6,5] [] [] t37460 = true := by
  dsimp only [t37460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69896_ok,t69897_ok,t69898_ok,t69899_ok,t69900_ok]
  decide +kernel
def t37459 : CertTree := (.branch false t69891 [(2,t69892),(3,t69893),(6,t69894),(8,t69895)])
theorem t37459_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,4,0,6,5] [] [] t37459 = true := by
  dsimp only [t37459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69891_ok,t69892_ok,t69893_ok,t69894_ok,t69895_ok]
  decide +kernel
def t37458 : CertTree := (.branch false t69886 [(2,t69887),(4,t69888),(6,t69889),(8,t69890)])
theorem t37458_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,4,0,6,5] [] [] t37458 = true := by
  dsimp only [t37458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69886_ok,t69887_ok,t69888_ok,t69889_ok,t69890_ok]
  decide +kernel
def t37457 : CertTree := (.conflictDup 0 3 9 11)
theorem t37457_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,4,0,6,5] [] [] t37457 = true := by
  decide +kernel
def t37456 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37456_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,4,0,6,5] [8] [] t37456 = true := by
  decide +kernel
def t37455 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t37455_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,4,8,6,5] [] [] t37455 = true := by
  decide +kernel
def t37454 : CertTree := (.branch false t69881 [(2,t69882),(3,t69883),(5,t69884),(8,t69885)])
theorem t37454_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,4,0,6,5] [] [] t37454 = true := by
  dsimp only [t37454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69881_ok,t69882_ok,t69883_ok,t69884_ok,t69885_ok]
  decide +kernel
def t37453 : CertTree := (.branch false t69876 [(2,t69877),(3,t69878),(6,t69879),(8,t69880)])
theorem t37453_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,4,0,6,5] [] [] t37453 = true := by
  dsimp only [t37453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69876_ok,t69877_ok,t69878_ok,t69879_ok,t69880_ok]
  decide +kernel
def t37452 : CertTree := (.branch false t69871 [(2,t69872),(5,t69873),(6,t69874),(8,t69875)])
theorem t37452_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,4,0,6,5] [] [] t37452 = true := by
  dsimp only [t37452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69871_ok,t69872_ok,t69873_ok,t69874_ok,t69875_ok]
  decide +kernel
def t37451 : CertTree := (.conflictDup 0 3 9 11)
theorem t37451_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,4,0,6,5] [] [] t37451 = true := by
  decide +kernel
def t37450 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37450_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,4,0,6,5] [8] [] t37450 = true := by
  decide +kernel
def t37449 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t37449_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,4,8,6,5] [] [] t37449 = true := by
  decide +kernel
def t37448 : CertTree := (.branch false t69866 [(2,t69867),(4,t69868),(5,t69869),(8,t69870)])
theorem t37448_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,8,4,0,6,5] [] [] t37448 = true := by
  dsimp only [t37448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69866_ok,t69867_ok,t69868_ok,t69869_ok,t69870_ok]
  decide +kernel
def t37447 : CertTree := (.branch false t69861 [(2,t69862),(4,t69863),(6,t69864),(8,t69865)])
theorem t37447_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,0,4,0,6,5] [] [] t37447 = true := by
  dsimp only [t37447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69861_ok,t69862_ok,t69863_ok,t69864_ok,t69865_ok]
  decide +kernel
def t37446 : CertTree := (.branch false t69856 [(2,t69857),(5,t69858),(6,t69859),(8,t69860)])
theorem t37446_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,0,4,0,6,5] [] [] t37446 = true := by
  dsimp only [t37446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69856_ok,t69857_ok,t69858_ok,t69859_ok,t69860_ok]
  decide +kernel
def t37445 : CertTree := (.conflictDup 0 3 9 11)
theorem t37445_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,0,4,0,6,5] [] [] t37445 = true := by
  decide +kernel
def t37444 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t37444_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,4,0,6,5] [8] [] t37444 = true := by
  decide +kernel
def t18853 : CertTree := (.conflictDup 7 9 9 11)
theorem t18853_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,4,7,6,5] [] [] t18853 = true := by
  decide +kernel
def t18852 : CertTree := (.conflictDup 6 8 9 11)
theorem t18852_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,4,0,6,5] [] [] t18852 = true := by
  decide +kernel
def t18851 : CertTree := (.branch false t37456 [(2,t37457),(3,t37458),(4,t37459),(6,t37460),(8,t37461)])
theorem t18851_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,4,0,6,5] [] [] t18851 = true := by
  dsimp only [t18851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37456_ok,t37457_ok,t37458_ok,t37459_ok,t37460_ok,t37461_ok]
  decide +kernel
def t18850 : CertTree := (.branch false t37450 [(2,t37451),(3,t37452),(5,t37453),(6,t37454),(8,t37455)])
theorem t18850_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,4,0,6,5] [] [] t18850 = true := by
  dsimp only [t18850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37450_ok,t37451_ok,t37452_ok,t37453_ok,t37454_ok,t37455_ok]
  decide +kernel
def t18849 : CertTree := (.branch false t37444 [(2,t37445),(4,t37446),(5,t37447),(6,t37448),(8,t37449)])
theorem t18849_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,4,0,6,5] [] [] t18849 = true := by
  dsimp only [t18849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37444_ok,t37445_ok,t37446_ok,t37447_ok,t37448_ok,t37449_ok]
  decide +kernel
def t18848 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t18848_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,4,0,6,5] [] [] t18848 = true := by
  decide +kernel
def t18847 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t18847_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,4,0,6,5] [7] [] t18847 = true := by
  decide +kernel
def t8789 : CertTree := (.dual 10001 [(1667,p 0x5cb5249a279a58841842082102),(1666,p 0xb52889e6962108),(3334,p 0x2279a294a)] [])
theorem t8789_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,0,0,4,0,5] [] [] t8789 = true := by
  decide +kernel
def t8788 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t8788_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,0,4,0,5] [6] [] t8788 = true := by
  decide +kernel
def t8763 : CertTree := (.branch false t18847 [(2,t18848),(3,t18849),(4,t18850),(5,t18851),(6,t18852),(8,t18853)])
theorem t8763_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,4,0,6,5] [] [] t8763 = true := by
  dsimp only [t8763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18847_ok,t18848_ok,t18849_ok,t18850_ok,t18851_ok,t18852_ok,t18853_ok]
  decide +kernel
end Pure12L85
