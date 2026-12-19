import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159146 : CertTree := (.conflictDup 3 6 8 11)
theorem t159146_ok : checkTreeNode 12 85 13 [1,2,0,9,8,6,10,5,12,7,4] [] [] t159146 = true := by
  decide +kernel
def t159145 : CertTree := (.conflictDup 0 3 6 8)
theorem t159145_ok : checkTreeNode 12 85 13 [1,2,12,9,8,6,10,5,0,7,4] [] [] t159145 = true := by
  decide +kernel
def t159144 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159144_ok : checkTreeNode 12 85 13 [1,2,0,9,8,6,10,5,0,7,4] [12] [] t159144 = true := by
  decide +kernel
def t159143 : CertTree := (.conflictDup 3 6 7 10)
theorem t159143_ok : checkTreeNode 12 85 13 [1,2,0,8,10,6,9,5,12,7,4] [] [] t159143 = true := by
  decide +kernel
def t159142 : CertTree := (.conflictDup 1 3 6 8)
theorem t159142_ok : checkTreeNode 12 85 13 [1,2,12,8,10,6,9,5,0,7,4] [] [] t159142 = true := by
  decide +kernel
def t159141 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159141_ok : checkTreeNode 12 85 13 [1,2,0,8,10,6,9,5,0,7,4] [12] [] t159141 = true := by
  decide +kernel
def t120152 : CertTree := (.branch false t159144 [(2,t159145),(8,t159146)])
theorem t120152_ok : checkTreeNode 12 85 12 [1,2,0,9,8,6,10,5,0,7,4] [] [] t120152 = true := by
  dsimp only [t120152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159144_ok,t159145_ok,t159146_ok]
  decide +kernel
def t120151 : CertTree := (.branch false t159141 [(2,t159142),(8,t159143)])
theorem t120151_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,9,5,0,7,4] [] [] t120151 = true := by
  dsimp only [t120151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159141_ok,t159142_ok,t159143_ok]
  decide +kernel
def t120150 : CertTree := (.conflictDup 6 8 8 10)
theorem t120150_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,11,5,7,9,4] [] [] t120150 = true := by
  decide +kernel
def t120149 : CertTree := (.conflictDup 1 3 9 11)
theorem t120149_ok : checkTreeNode 12 85 12 [1,2,11,10,8,6,0,5,7,9,4] [] [] t120149 = true := by
  decide +kernel
def t120148 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120148_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,0,5,7,9,4] [11] [] t120148 = true := by
  decide +kernel
def t120147 : CertTree := (.conflictDup 3 6 8 11)
theorem t120147_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,9,5,11,8,4] [] [] t120147 = true := by
  decide +kernel
def t120146 : CertTree := (.conflictDup 0 3 6 8)
theorem t120146_ok : checkTreeNode 12 85 12 [1,2,11,7,10,6,9,5,0,8,4] [] [] t120146 = true := by
  decide +kernel
def t120145 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t120145_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,9,5,0,8,4] [11] [] t120145 = true := by
  decide +kernel
def t82884 : CertTree := (.conflictDup 6 8 8 10)
theorem t82884_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,10,5,8,7,4] [] [] t82884 = true := by
  decide +kernel
def t82883 : CertTree := (.conflictDup 3 5 8 11)
theorem t82883_ok : checkTreeNode 12 85 11 [1,2,0,9,10,6,0,5,8,7,4] [] [] t82883 = true := by
  decide +kernel
def t82882 : CertTree := (.conflictDup 2 4 8 11)
theorem t82882_ok : checkTreeNode 12 85 11 [1,2,10,9,0,6,0,5,8,7,4] [] [] t82882 = true := by
  decide +kernel
def t82881 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82881_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,0,5,8,7,4] [10] [] t82881 = true := by
  decide +kernel
def t82880 : CertTree := (.conflictDup 4 6 7 9)
theorem t82880_ok : checkTreeNode 12 85 11 [1,2,0,0,9,6,8,5,10,7,4] [] [] t82880 = true := by
  decide +kernel
def t82879 : CertTree := (.conflictDup 3 5 5 8)
theorem t82879_ok : checkTreeNode 12 85 11 [1,2,0,10,9,6,8,5,0,7,4] [] [] t82879 = true := by
  decide +kernel
def t82878 : CertTree := (.conflictDup 0 3 6 8)
theorem t82878_ok : checkTreeNode 12 85 11 [1,2,10,0,9,6,8,5,0,7,4] [] [] t82878 = true := by
  decide +kernel
def t82877 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82877_ok : checkTreeNode 12 85 11 [1,2,0,0,9,6,8,5,0,7,4] [10] [] t82877 = true := by
  decide +kernel
def t82876 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82876_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,8,5,10,7,4] [] [] t82876 = true := by
  decide +kernel
def t82875 : CertTree := (.conflictDup 3 5 5 8)
theorem t82875_ok : checkTreeNode 12 85 11 [1,2,0,9,10,6,8,5,0,7,4] [] [] t82875 = true := by
  decide +kernel
def t82874 : CertTree := (.conflictDup 0 3 6 8)
theorem t82874_ok : checkTreeNode 12 85 11 [1,2,10,9,0,6,8,5,0,7,4] [] [] t82874 = true := by
  decide +kernel
def t82873 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82873_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,8,5,0,7,4] [10] [] t82873 = true := by
  decide +kernel
def t82872 : CertTree := (.conflictDup 3 5 8 10)
theorem t82872_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,5,10,7,4] [] [] t82872 = true := by
  decide +kernel
def t82871 : CertTree := (.advance 9 11 t120152)
theorem t82871_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,10,5,0,7,4] [] [] t82871 = true := by
  dsimp only [t82871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120152_ok]
  decide +kernel
def t82870 : CertTree := (.dual 5 [(1,p 0x1729282241cc),(1,p 0x39ce)] [])
theorem t82870_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,0,5,0,7,4] [] [] t82870 = true := by
  decide +kernel
def t82869 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82869_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,5,0,7,4] [10] [] t82869 = true := by
  decide +kernel
def t82868 : CertTree := (.conflictDup 5 7 8 10)
theorem t82868_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,10,5,9,7,4] [] [] t82868 = true := by
  decide +kernel
def t82867 : CertTree := (.conflictDup 4 6 8 10)
theorem t82867_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,0,5,9,7,4] [] [] t82867 = true := by
  decide +kernel
def t82866 : CertTree := (.conflictDup 1 4 8 11)
theorem t82866_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,0,5,9,7,4] [] [] t82866 = true := by
  decide +kernel
def t82865 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82865_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,5,9,7,4] [10] [] t82865 = true := by
  decide +kernel
def t82864 : CertTree := (.conflictDup 5 7 7 9)
theorem t82864_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,9,5,10,7,4] [] [] t82864 = true := by
  decide +kernel
def t82863 : CertTree := (.advance 9 11 t120151)
theorem t82863_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,9,5,0,7,4] [] [] t82863 = true := by
  dsimp only [t82863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120151_ok]
  decide +kernel
def t82862 : CertTree := (.conflictDup 1 4 5 8)
theorem t82862_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,9,5,0,7,4] [] [] t82862 = true := by
  decide +kernel
def t82861 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82861_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,9,5,0,7,4] [10] [] t82861 = true := by
  decide +kernel
def t82860 : CertTree := (.conflictDup 3 5 8 10)
theorem t82860_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,5,10,7,4] [] [] t82860 = true := by
  decide +kernel
def t82859 : CertTree := (.conflictDup 4 6 6 8)
theorem t82859_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,10,5,0,7,4] [] [] t82859 = true := by
  decide +kernel
def t82858 : CertTree := (.dual 5 [(1,p 0x1729282241cc),(1,p 0x39ce)] [])
theorem t82858_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,0,5,0,7,4] [] [] t82858 = true := by
  decide +kernel
def t82857 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82857_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,5,0,7,4] [10] [] t82857 = true := by
  decide +kernel
def t82856 : CertTree := (.conflictDup 5 7 8 10)
theorem t82856_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,10,5,7,9,4] [] [] t82856 = true := by
  decide +kernel
def t82855 : CertTree := (.branch false t120148 [(2,t120149),(6,t120150)])
theorem t82855_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,0,5,7,9,4] [] [] t82855 = true := by
  dsimp only [t82855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120148_ok,t120149_ok,t120150_ok]
  decide +kernel
def t82854 : CertTree := (.conflictDup 0 3 9 11)
theorem t82854_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,0,5,7,9,4] [] [] t82854 = true := by
  decide +kernel
def t82853 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82853_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,0,5,7,9,4] [10] [] t82853 = true := by
  decide +kernel
def t82852 : CertTree := (.conflictDup 4 6 9 11)
theorem t82852_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,5,7,10,4] [] [] t82852 = true := by
  decide +kernel
def t82851 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t82851_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,10,5,7,0,4] [] [] t82851 = true := by
  decide +kernel
def t82850 : CertTree := (.conflictDup 1 3 7 9)
theorem t82850_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,0,5,7,0,4] [] [] t82850 = true := by
  decide +kernel
def t82849 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82849_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,0,5,7,0,4] [10] [] t82849 = true := by
  decide +kernel
def t82848 : CertTree := (.conflictDup 5 7 8 10)
theorem t82848_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,10,5,7,9,4] [] [] t82848 = true := by
  decide +kernel
def t82847 : CertTree := (.conflictDup 4 6 8 10)
theorem t82847_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,0,5,7,9,4] [] [] t82847 = true := by
  decide +kernel
def t82846 : CertTree := (.conflictDup 0 3 9 11)
theorem t82846_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,0,5,7,9,4] [] [] t82846 = true := by
  decide +kernel
def t82845 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82845_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,5,7,9,4] [10] [] t82845 = true := by
  decide +kernel
def t82844 : CertTree := (.conflictDup 3 5 8 10)
theorem t82844_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,5,7,10,4] [] [] t82844 = true := by
  decide +kernel
def t82843 : CertTree := (.conflictDup 4 6 6 8)
theorem t82843_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,10,5,7,0,4] [] [] t82843 = true := by
  decide +kernel
def t82842 : CertTree := (.conflictDup 1 3 7 9)
theorem t82842_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,0,5,7,0,4] [] [] t82842 = true := by
  decide +kernel
def t82841 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82841_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,0,5,7,0,4] [10] [] t82841 = true := by
  decide +kernel
def t82840 : CertTree := (.conflictDup 5 8 8 11)
theorem t82840_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,10,5,9,8,4] [] [] t82840 = true := by
  decide +kernel
def t82839 : CertTree := (.conflictDup 3 5 8 10)
theorem t82839_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,0,5,9,8,4] [] [] t82839 = true := by
  decide +kernel
def t82838 : CertTree := (.conflictDup 1 3 9 11)
theorem t82838_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,0,5,9,8,4] [] [] t82838 = true := by
  decide +kernel
def t82837 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82837_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,0,5,9,8,4] [10] [] t82837 = true := by
  decide +kernel
def t82836 : CertTree := (.conflictDup 4 7 8 11)
theorem t82836_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,9,5,10,8,4] [] [] t82836 = true := by
  decide +kernel
def t82835 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t82835_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,9,5,0,8,4] [] [] t82835 = true := by
  decide +kernel
def t82834 : CertTree := (.conflictDup 1 3 9 11)
theorem t82834_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,9,5,0,8,4] [] [] t82834 = true := by
  decide +kernel
def t82833 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82833_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,9,5,0,8,4] [10] [] t82833 = true := by
  decide +kernel
def t82832 : CertTree := (.conflictDup 3 6 8 11)
theorem t82832_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,0,5,10,8,4] [] [] t82832 = true := by
  decide +kernel
def t82831 : CertTree := (.conflictDup 3 5 5 7)
theorem t82831_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,10,5,0,8,4] [] [] t82831 = true := by
  decide +kernel
def t82830 : CertTree := (.conflictDup 1 3 9 11)
theorem t82830_ok : checkTreeNode 12 85 11 [1,2,10,9,7,6,0,5,0,8,4] [] [] t82830 = true := by
  decide +kernel
def t82829 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82829_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,0,5,0,8,4] [10] [] t82829 = true := by
  decide +kernel
def t82828 : CertTree := (.conflictDup 7 9 9 11)
theorem t82828_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,5,9,10,4] [] [] t82828 = true := by
  decide +kernel
def t82827 : CertTree := (.conflictDup 3 5 6 8)
theorem t82827_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,10,5,9,0,4] [] [] t82827 = true := by
  decide +kernel
def t82826 : CertTree := (.conflictDup 0 3 4 6)
theorem t82826_ok : checkTreeNode 12 85 11 [1,2,10,8,7,6,0,5,9,0,4] [] [] t82826 = true := by
  decide +kernel
def t82825 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82825_ok : checkTreeNode 12 85 11 [1,2,0,8,7,6,0,5,9,0,4] [10] [] t82825 = true := by
  decide +kernel
def t82824 : CertTree := (.conflictDup 5 8 8 11)
theorem t82824_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,10,5,9,8,4] [] [] t82824 = true := by
  decide +kernel
def t82823 : CertTree := (.conflictDup 3 5 8 10)
theorem t82823_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,0,5,9,8,4] [] [] t82823 = true := by
  decide +kernel
def t82822 : CertTree := (.conflictDup 1 3 9 11)
theorem t82822_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,0,5,9,8,4] [] [] t82822 = true := by
  decide +kernel
def t82821 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82821_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,0,5,9,8,4] [10] [] t82821 = true := by
  decide +kernel
def t82820 : CertTree := (.conflictDup 5 7 7 9)
theorem t82820_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,9,5,10,8,4] [] [] t82820 = true := by
  decide +kernel
def t82819 : CertTree := (.branch false t120145 [(2,t120146),(8,t120147)])
theorem t82819_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,9,5,0,8,4] [] [] t82819 = true := by
  dsimp only [t82819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120145_ok,t120146_ok,t120147_ok]
  decide +kernel
def t82818 : CertTree := (.conflictDup 1 3 9 11)
theorem t82818_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,9,5,0,8,4] [] [] t82818 = true := by
  decide +kernel
def t82817 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82817_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,9,5,0,8,4] [10] [] t82817 = true := by
  decide +kernel
def t82816 : CertTree := (.conflictDup 3 6 8 11)
theorem t82816_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,5,10,8,4] [] [] t82816 = true := by
  decide +kernel
def t82815 : CertTree := (.conflictDup 4 6 6 8)
theorem t82815_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,10,5,0,8,4] [] [] t82815 = true := by
  decide +kernel
def t82814 : CertTree := (.conflictDup 1 3 9 11)
theorem t82814_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,0,5,0,8,4] [] [] t82814 = true := by
  decide +kernel
def t82813 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82813_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,5,0,8,4] [10] [] t82813 = true := by
  decide +kernel
def t82812 : CertTree := (.conflictDup 3 6 8 11)
theorem t82812_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,5,8,10,4] [] [] t82812 = true := by
  decide +kernel
def t82811 : CertTree := (.conflictDup 4 6 6 8)
theorem t82811_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,10,5,8,0,4] [] [] t82811 = true := by
  decide +kernel
def t82810 : CertTree := (.conflictDup 0 3 7 9)
theorem t82810_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,0,5,8,0,4] [] [] t82810 = true := by
  decide +kernel
def t82809 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82809_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,0,5,8,0,4] [10] [] t82809 = true := by
  decide +kernel
def t82808 : CertTree := (.conflictDup 3 5 7 9)
theorem t82808_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,5,10,9,4] [] [] t82808 = true := by
  decide +kernel
def t82807 : CertTree := (.conflictDup 3 5 6 8)
theorem t82807_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,10,5,0,9,4] [] [] t82807 = true := by
  decide +kernel
def t82806 : CertTree := (.conflictDup 0 3 9 11)
theorem t82806_ok : checkTreeNode 12 85 11 [1,2,10,7,8,6,0,5,0,9,4] [] [] t82806 = true := by
  decide +kernel
def t82805 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82805_ok : checkTreeNode 12 85 11 [1,2,0,7,8,6,0,5,0,9,4] [10] [] t82805 = true := by
  decide +kernel
def t47156 : CertTree := (.conflictDup 5 7 8 10)
theorem t47156_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,9,5,8,7,4] [] [] t47156 = true := by
  decide +kernel
def t47155 : CertTree := (.conflictDup 4 6 8 10)
theorem t47155_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,0,5,8,7,4] [] [] t47155 = true := by
  decide +kernel
def t47154 : CertTree := (.branch false t82881 [(2,t82882),(4,t82883),(6,t82884)])
theorem t47154_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,0,5,8,7,4] [] [] t47154 = true := by
  dsimp only [t47154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82881_ok,t82882_ok,t82883_ok,t82884_ok]
  decide +kernel
def t47153 : CertTree := (.conflictDup 1 3 9 11)
theorem t47153_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,0,5,8,7,4] [] [] t47153 = true := by
  decide +kernel
def t47152 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t47152_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,0,5,8,7,4] [9] [] t47152 = true := by
  decide +kernel
def t47151 : CertTree := (.conflictDup 5 7 7 9)
theorem t47151_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,5,9,7,4] [] [] t47151 = true := by
  decide +kernel
def t47150 : CertTree := (.branch false t82877 [(2,t82878),(3,t82879),(8,t82880)])
theorem t47150_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,8,5,0,7,4] [] [] t47150 = true := by
  dsimp only [t47150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82877_ok,t82878_ok,t82879_ok,t82880_ok]
  decide +kernel
def t47149 : CertTree := (.branch false t82873 [(2,t82874),(4,t82875),(8,t82876)])
theorem t47149_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,8,5,0,7,4] [] [] t47149 = true := by
  dsimp only [t47149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82873_ok,t82874_ok,t82875_ok,t82876_ok]
  decide +kernel
def t47148 : CertTree := (.conflictDup 1 3 9 11)
theorem t47148_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,8,5,0,7,4] [] [] t47148 = true := by
  decide +kernel
def t47147 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t47147_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,5,0,7,4] [9] [] t47147 = true := by
  decide +kernel
def t47146 : CertTree := (.conflictDup 4 6 7 9)
theorem t47146_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,5,9,7,4] [] [] t47146 = true := by
  decide +kernel
def t47145 : CertTree := (.conflictDup 4 6 6 8)
theorem t47145_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,9,5,0,7,4] [] [] t47145 = true := by
  decide +kernel
def t47144 : CertTree := (.branch false t82869 [(2,t82870),(6,t82871),(8,t82872)])
theorem t47144_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,0,5,0,7,4] [] [] t47144 = true := by
  dsimp only [t47144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82869_ok,t82870_ok,t82871_ok,t82872_ok]
  decide +kernel
def t47143 : CertTree := (.conflictDup 1 3 9 11)
theorem t47143_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,0,5,0,7,4] [] [] t47143 = true := by
  decide +kernel
def t47142 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t47142_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,5,0,7,4] [9] [] t47142 = true := by
  decide +kernel
def t47141 : CertTree := (.branch false t82865 [(2,t82866),(4,t82867),(6,t82868)])
theorem t47141_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,5,9,7,4] [] [] t47141 = true := by
  dsimp only [t47141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82865_ok,t82866_ok,t82867_ok,t82868_ok]
  decide +kernel
def t47140 : CertTree := (.branch false t82861 [(2,t82862),(4,t82863),(8,t82864)])
theorem t47140_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,9,5,0,7,4] [] [] t47140 = true := by
  dsimp only [t47140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82861_ok,t82862_ok,t82863_ok,t82864_ok]
  decide +kernel
def t47139 : CertTree := (.branch false t82857 [(2,t82858),(6,t82859),(8,t82860)])
theorem t47139_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,0,5,0,7,4] [] [] t47139 = true := by
  dsimp only [t47139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82857_ok,t82858_ok,t82859_ok,t82860_ok]
  decide +kernel
def t47138 : CertTree := (.conflictDup 1 3 9 11)
theorem t47138_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,0,5,0,7,4] [] [] t47138 = true := by
  decide +kernel
def t47137 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t47137_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,5,0,7,4] [9] [] t47137 = true := by
  decide +kernel
def t47136 : CertTree := (.branch false t82853 [(2,t82854),(3,t82855),(6,t82856)])
theorem t47136_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,5,7,9,4] [] [] t47136 = true := by
  dsimp only [t47136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82853_ok,t82854_ok,t82855_ok,t82856_ok]
  decide +kernel
def t47135 : CertTree := (.conflictDup 4 6 6 8)
theorem t47135_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,9,5,7,0,4] [] [] t47135 = true := by
  decide +kernel
def t47134 : CertTree := (.branch false t82849 [(2,t82850),(6,t82851),(9,t82852)])
theorem t47134_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,0,5,7,0,4] [] [] t47134 = true := by
  dsimp only [t47134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82849_ok,t82850_ok,t82851_ok,t82852_ok]
  decide +kernel
def t47133 : CertTree := (.conflictDup 0 3 7 9)
theorem t47133_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,0,5,7,0,4] [] [] t47133 = true := by
  decide +kernel
def t47132 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t47132_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,5,7,0,4] [9] [] t47132 = true := by
  decide +kernel
def t47131 : CertTree := (.branch false t82845 [(2,t82846),(4,t82847),(6,t82848)])
theorem t47131_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,5,7,9,4] [] [] t47131 = true := by
  dsimp only [t47131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82845_ok,t82846_ok,t82847_ok,t82848_ok]
  decide +kernel
def t47130 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47130_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,9,5,7,0,4] [] [] t47130 = true := by
  decide +kernel
def t47129 : CertTree := (.branch false t82841 [(2,t82842),(6,t82843),(9,t82844)])
theorem t47129_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,0,5,7,0,4] [] [] t47129 = true := by
  dsimp only [t47129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82841_ok,t82842_ok,t82843_ok,t82844_ok]
  decide +kernel
def t47128 : CertTree := (.conflictDup 0 3 7 9)
theorem t47128_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,0,5,7,0,4] [] [] t47128 = true := by
  decide +kernel
def t47127 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47127_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,5,7,0,4] [9] [] t47127 = true := by
  decide +kernel
def t47126 : CertTree := (.conflictDup 5 7 9 11)
theorem t47126_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,5,0,9,4] [] [] t47126 = true := by
  decide +kernel
def t47125 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47125_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,5,9,0,4] [] [] t47125 = true := by
  decide +kernel
def t47124 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t47124_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,7,5,0,0,4] [] [] t47124 = true := by
  decide +kernel
def t47123 : CertTree := (.conflictDup 0 3 6 8)
theorem t47123_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,7,5,0,0,4] [] [] t47123 = true := by
  decide +kernel
def t47122 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t47122_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,5,0,0,4] [9] [] t47122 = true := by
  decide +kernel
def t47121 : CertTree := (.branch false t82837 [(2,t82838),(3,t82839),(6,t82840)])
theorem t47121_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,5,9,8,4] [] [] t47121 = true := by
  dsimp only [t47121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82837_ok,t82838_ok,t82839_ok,t82840_ok]
  decide +kernel
def t47120 : CertTree := (.branch false t82833 [(2,t82834),(3,t82835),(8,t82836)])
theorem t47120_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,9,5,0,8,4] [] [] t47120 = true := by
  dsimp only [t47120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82833_ok,t82834_ok,t82835_ok,t82836_ok]
  decide +kernel
def t47119 : CertTree := (.branch false t82829 [(2,t82830),(6,t82831),(8,t82832)])
theorem t47119_ok : checkTreeNode 12 85 10 [1,2,0,9,7,6,0,5,0,8,4] [] [] t47119 = true := by
  dsimp only [t47119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82829_ok,t82830_ok,t82831_ok,t82832_ok]
  decide +kernel
def t47118 : CertTree := (.conflictDup 0 3 9 11)
theorem t47118_ok : checkTreeNode 12 85 10 [1,2,9,0,7,6,0,5,0,8,4] [] [] t47118 = true := by
  decide +kernel
def t47117 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t47117_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,0,5,0,8,4] [9] [] t47117 = true := by
  decide +kernel
def t47116 : CertTree := (.conflictDup 4 6 9 11)
theorem t47116_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,5,0,9,4] [] [] t47116 = true := by
  decide +kernel
def t47115 : CertTree := (.branch false t82825 [(2,t82826),(6,t82827),(9,t82828)])
theorem t47115_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,5,9,0,4] [] [] t47115 = true := by
  dsimp only [t47115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82825_ok,t82826_ok,t82827_ok,t82828_ok]
  decide +kernel
def t47114 : CertTree := (.conflictDup 3 5 5 7)
theorem t47114_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,9,5,0,0,4] [] [] t47114 = true := by
  decide +kernel
def t47113 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t47113_ok : checkTreeNode 12 85 10 [1,2,9,8,7,6,0,5,0,0,4] [] [] t47113 = true := by
  decide +kernel
def t47112 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t47112_ok : checkTreeNode 12 85 10 [1,2,0,8,7,6,0,5,0,0,4] [9] [] t47112 = true := by
  decide +kernel
def t47111 : CertTree := (.branch false t82821 [(2,t82822),(4,t82823),(6,t82824)])
theorem t47111_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,5,9,8,4] [] [] t47111 = true := by
  dsimp only [t47111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82821_ok,t82822_ok,t82823_ok,t82824_ok]
  decide +kernel
def t47110 : CertTree := (.branch false t82817 [(2,t82818),(4,t82819),(8,t82820)])
theorem t47110_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,9,5,0,8,4] [] [] t47110 = true := by
  dsimp only [t47110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82817_ok,t82818_ok,t82819_ok,t82820_ok]
  decide +kernel
def t47109 : CertTree := (.branch false t82813 [(2,t82814),(6,t82815),(8,t82816)])
theorem t47109_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,0,5,0,8,4] [] [] t47109 = true := by
  dsimp only [t47109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82813_ok,t82814_ok,t82815_ok,t82816_ok]
  decide +kernel
def t47108 : CertTree := (.conflictDup 0 3 9 11)
theorem t47108_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,0,5,0,8,4] [] [] t47108 = true := by
  decide +kernel
def t47107 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t47107_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,5,0,8,4] [9] [] t47107 = true := by
  decide +kernel
def t47106 : CertTree := (.conflictDup 7 9 9 11)
theorem t47106_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,5,8,9,4] [] [] t47106 = true := by
  decide +kernel
def t47105 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47105_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,9,5,8,0,4] [] [] t47105 = true := by
  decide +kernel
def t47104 : CertTree := (.branch false t82809 [(2,t82810),(6,t82811),(9,t82812)])
theorem t47104_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,0,5,8,0,4] [] [] t47104 = true := by
  dsimp only [t47104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82809_ok,t82810_ok,t82811_ok,t82812_ok]
  decide +kernel
def t47103 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t47103_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,0,5,8,0,4] [] [] t47103 = true := by
  decide +kernel
def t47102 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47102_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,0,5,8,0,4] [9] [] t47102 = true := by
  decide +kernel
def t47101 : CertTree := (.conflictDup 6 8 9 11)
theorem t47101_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,5,0,9,4] [] [] t47101 = true := by
  decide +kernel
def t47100 : CertTree := (.conflictDup 5 7 7 9)
theorem t47100_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,5,9,0,4] [] [] t47100 = true := by
  decide +kernel
def t47099 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t47099_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,8,5,0,0,4] [] [] t47099 = true := by
  decide +kernel
def t47098 : CertTree := (.conflictDup 0 4 5 8)
theorem t47098_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,8,5,0,0,4] [] [] t47098 = true := by
  decide +kernel
def t47097 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t47097_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,8,5,0,0,4] [9] [] t47097 = true := by
  decide +kernel
def t47096 : CertTree := (.branch false t82805 [(2,t82806),(6,t82807),(8,t82808)])
theorem t47096_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,5,0,9,4] [] [] t47096 = true := by
  dsimp only [t47096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82805_ok,t82806_ok,t82807_ok,t82808_ok]
  decide +kernel
def t47095 : CertTree := (.conflictDup 4 6 7 9)
theorem t47095_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,5,9,0,4] [] [] t47095 = true := by
  decide +kernel
def t47094 : CertTree := (.conflictDup 4 6 6 8)
theorem t47094_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,9,5,0,0,4] [] [] t47094 = true := by
  decide +kernel
def t47093 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t47093_ok : checkTreeNode 12 85 10 [1,2,9,7,8,6,0,5,0,0,4] [] [] t47093 = true := by
  decide +kernel
def t47092 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t47092_ok : checkTreeNode 12 85 10 [1,2,0,7,8,6,0,5,0,0,4] [9] [] t47092 = true := by
  decide +kernel
def t23948 : CertTree := (.branch false t47152 [(2,t47153),(3,t47154),(4,t47155),(6,t47156)])
theorem t23948_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,5,8,7,4] [] [] t23948 = true := by
  dsimp only [t23948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47152_ok,t47153_ok,t47154_ok,t47155_ok,t47156_ok]
  decide +kernel
def t23947 : CertTree := (.branch false t47147 [(2,t47148),(3,t47149),(4,t47150),(8,t47151)])
theorem t23947_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,5,0,7,4] [] [] t23947 = true := by
  dsimp only [t23947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47147_ok,t47148_ok,t47149_ok,t47150_ok,t47151_ok]
  decide +kernel
def t23946 : CertTree := (.branch false t47142 [(2,t47143),(3,t47144),(6,t47145),(8,t47146)])
theorem t23946_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,5,0,7,4] [] [] t23946 = true := by
  dsimp only [t23946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47142_ok,t47143_ok,t47144_ok,t47145_ok,t47146_ok]
  decide +kernel
def t23945 : CertTree := (.branch false t47137 [(2,t47138),(4,t47139),(6,t47140),(8,t47141)])
theorem t23945_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,5,0,7,4] [] [] t23945 = true := by
  dsimp only [t23945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47137_ok,t47138_ok,t47139_ok,t47140_ok,t47141_ok]
  decide +kernel
def t23944 : CertTree := (.conflictDup 0 3 9 11)
theorem t23944_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,5,0,7,4] [] [] t23944 = true := by
  decide +kernel
def t23943 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23943_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,5,0,7,4] [8] [] t23943 = true := by
  decide +kernel
def t23942 : CertTree := (.conflictDup 7 9 9 11)
theorem t23942_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,5,7,8,4] [] [] t23942 = true := by
  decide +kernel
def t23941 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23941_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,5,7,0,4] [] [] t23941 = true := by
  decide +kernel
def t23940 : CertTree := (.branch false t47132 [(2,t47133),(3,t47134),(6,t47135),(9,t47136)])
theorem t23940_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,5,7,0,4] [] [] t23940 = true := by
  dsimp only [t23940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47132_ok,t47133_ok,t47134_ok,t47135_ok,t47136_ok]
  decide +kernel
def t23939 : CertTree := (.branch false t47127 [(2,t47128),(4,t47129),(6,t47130),(9,t47131)])
theorem t23939_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,5,7,0,4] [] [] t23939 = true := by
  dsimp only [t23939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47127_ok,t47128_ok,t47129_ok,t47130_ok,t47131_ok]
  decide +kernel
def t23938 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e61e68a41842082102),(1,p 0x5a941ce71a2108)] [])
theorem t23938_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,5,7,0,4] [] [] t23938 = true := by
  decide +kernel
def t23937 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t23937_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,5,7,0,4] [8] [] t23937 = true := by
  decide +kernel
def t23936 : CertTree := (.conflictDup 6 8 9 11)
theorem t23936_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,5,0,8,4] [] [] t23936 = true := by
  decide +kernel
def t23935 : CertTree := (.conflictDup 5 7 7 9)
theorem t23935_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,5,8,0,4] [] [] t23935 = true := by
  decide +kernel
def t23934 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e2d2612929134618830c2),(555,p 0x2ea92940b1c318818c2),(556,p 0x2e992940b1c318818c2)] [])
theorem t23934_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,7,5,0,0,4] [] [] t23934 = true := by
  decide +kernel
def t23933 : CertTree := (.branch false t47122 [(2,t47123),(4,t47124),(8,t47125),(9,t47126)])
theorem t23933_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,7,5,0,0,4] [] [] t23933 = true := by
  dsimp only [t23933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47122_ok,t47123_ok,t47124_ok,t47125_ok,t47126_ok]
  decide +kernel
def t23932 : CertTree := (.dual 5000 [(769,p 0xbaa4a5025271e58841842082102),(385,p 0x5d525281a2108),(769,p 0x172529162108)] [])
theorem t23932_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,7,5,0,0,4] [] [] t23932 = true := by
  decide +kernel
def t23931 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23931_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,5,0,0,4] [8] [] t23931 = true := by
  decide +kernel
def t23930 : CertTree := (.branch false t47117 [(2,t47118),(3,t47119),(6,t47120),(8,t47121)])
theorem t23930_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,5,0,8,4] [] [] t23930 = true := by
  dsimp only [t23930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47117_ok,t47118_ok,t47119_ok,t47120_ok,t47121_ok]
  decide +kernel
def t23929 : CertTree := (.conflictDup 4 6 7 9)
theorem t23929_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,5,8,0,4] [] [] t23929 = true := by
  decide +kernel
def t23928 : CertTree := (.conflictDup 4 6 6 8)
theorem t23928_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,8,5,0,0,4] [] [] t23928 = true := by
  decide +kernel
def t23927 : CertTree := (.branch false t47112 [(2,t47113),(6,t47114),(8,t47115),(9,t47116)])
theorem t23927_ok : checkTreeNode 12 85 9 [1,2,0,8,7,6,0,5,0,0,4] [] [] t23927 = true := by
  dsimp only [t23927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47112_ok,t47113_ok,t47114_ok,t47115_ok,t47116_ok]
  decide +kernel
def t23926 : CertTree := (.dual 10005 [(556,p 0x175cb4a0992730839468c41862083102),(1111,p 0xba64a504473982108),(1111,p 0x2e992940739c2108),(1111,p 0xb92948739c2108)] [])
theorem t23926_ok : checkTreeNode 12 85 9 [1,2,8,0,7,6,0,5,0,0,4] [] [] t23926 = true := by
  decide +kernel
def t23925 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t23925_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,0,5,0,0,4] [8] [] t23925 = true := by
  decide +kernel
def t23924 : CertTree := (.branch false t47107 [(2,t47108),(4,t47109),(6,t47110),(8,t47111)])
theorem t23924_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,5,0,8,4] [] [] t23924 = true := by
  dsimp only [t23924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47107_ok,t47108_ok,t47109_ok,t47110_ok,t47111_ok]
  decide +kernel
def t23923 : CertTree := (.branch false t47102 [(2,t47103),(4,t47104),(6,t47105),(9,t47106)])
theorem t23923_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,5,8,0,4] [] [] t23923 = true := by
  dsimp only [t23923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47102_ok,t47103_ok,t47104_ok,t47105_ok,t47106_ok]
  decide +kernel
def t23922 : CertTree := (.branch false t47097 [(2,t47098),(4,t47099),(8,t47100),(9,t47101)])
theorem t23922_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,8,5,0,0,4] [] [] t23922 = true := by
  dsimp only [t23922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47097_ok,t47098_ok,t47099_ok,t47100_ok,t47101_ok]
  decide +kernel
def t23921 : CertTree := (.branch false t47092 [(2,t47093),(6,t47094),(8,t47095),(9,t47096)])
theorem t23921_ok : checkTreeNode 12 85 9 [1,2,0,7,8,6,0,5,0,0,4] [] [] t23921 = true := by
  dsimp only [t23921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47092_ok,t47093_ok,t47094_ok,t47095_ok,t47096_ok]
  decide +kernel
def t23920 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t23920_ok : checkTreeNode 12 85 9 [1,2,8,7,0,6,0,5,0,0,4] [] [] t23920 = true := by
  decide +kernel
def t23919 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t23919_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,0,5,0,0,4] [8] [] t23919 = true := by
  decide +kernel
def t23918 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t23918_ok : checkTreeNode 12 85 9 [1,2,7,0,0,6,0,5,0,8,4] [] [] t23918 = true := by
  decide +kernel
def t23917 : CertTree := (.dual 10000 [(333,p 0x172d4916a41324e62268c41852082902),(667,p 0x172d4916a41320e61e68a41842082102),(667,p 0x16a5111ce61a2108),(1333,p 0x5a941ce7162108)] [])
theorem t23917_ok : checkTreeNode 12 85 9 [1,2,7,0,0,6,0,5,8,0,4] [] [] t23917 = true := by
  decide +kernel
def t23916 : CertTree := (.dual 5000 [(769,p 0xbaa4a5025271e58841842082102),(385,p 0x5d525281a2108),(769,p 0x172529162108)] [])
theorem t23916_ok : checkTreeNode 12 85 9 [1,2,7,0,0,6,8,5,0,0,4] [] [] t23916 = true := by
  decide +kernel
def t23915 : CertTree := (.dual 10 [(1,p 0x175cb4a0990730839468a41852082902),(1,p 0x2e992940839c2108),(1,p 0x5c94a439ce)] [])
theorem t23915_ok : checkTreeNode 12 85 9 [1,2,7,0,8,6,0,5,0,0,4] [] [] t23915 = true := by
  decide +kernel
def t23914 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t23914_ok : checkTreeNode 12 85 9 [1,2,7,8,0,6,0,5,0,0,4] [] [] t23914 = true := by
  decide +kernel
def t23913 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t23913_ok : checkTreeNode 12 85 9 [1,2,7,0,0,6,0,5,0,0,4] [8] [] t23913 = true := by
  decide +kernel
def t11399 : CertTree := (.branch false t23943 [(2,t23944),(3,t23945),(4,t23946),(6,t23947),(8,t23948)])
theorem t11399_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,5,0,7,4] [] [] t11399 = true := by
  dsimp only [t11399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23943_ok,t23944_ok,t23945_ok,t23946_ok,t23947_ok,t23948_ok]
  decide +kernel
def t11398 : CertTree := (.branch false t23937 [(2,t23938),(3,t23939),(4,t23940),(6,t23941),(9,t23942)])
theorem t11398_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,5,7,0,4] [] [] t11398 = true := by
  dsimp only [t11398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23937_ok,t23938_ok,t23939_ok,t23940_ok,t23941_ok,t23942_ok]
  decide +kernel
def t11397 : CertTree := (.branch false t23931 [(2,t23932),(3,t23933),(4,t23934),(8,t23935),(9,t23936)])
theorem t11397_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,7,5,0,0,4] [] [] t11397 = true := by
  dsimp only [t11397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23931_ok,t23932_ok,t23933_ok,t23934_ok,t23935_ok,t23936_ok]
  decide +kernel
def t11396 : CertTree := (.branch false t23925 [(2,t23926),(3,t23927),(6,t23928),(8,t23929),(9,t23930)])
theorem t11396_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,0,5,0,0,4] [] [] t11396 = true := by
  dsimp only [t11396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23925_ok,t23926_ok,t23927_ok,t23928_ok,t23929_ok,t23930_ok]
  decide +kernel
def t11395 : CertTree := (.branch false t23919 [(2,t23920),(4,t23921),(6,t23922),(8,t23923),(9,t23924)])
theorem t11395_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,0,5,0,0,4] [] [] t11395 = true := by
  dsimp only [t11395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23919_ok,t23920_ok,t23921_ok,t23922_ok,t23923_ok,t23924_ok]
  decide +kernel
def t11394 : CertTree := (.branch false t23913 [(3,t23914),(4,t23915),(6,t23916),(8,t23917),(9,t23918)])
theorem t11394_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,0,5,0,0,4] [] [] t11394 = true := by
  dsimp only [t11394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23913_ok,t23914_ok,t23915_ok,t23916_ok,t23917_ok,t23918_ok]
  decide +kernel
def t11393 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t11393_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,5,0,0,4] [7] [] t11393 = true := by
  decide +kernel
def t4584 : CertTree := (.branch false t11393 [(2,t11394),(3,t11395),(4,t11396),(6,t11397),(8,t11398),(9,t11399)])
theorem t4584_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,0,5,0,0,4] [] [] t4584 = true := by
  dsimp only [t4584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11393_ok,t11394_ok,t11395_ok,t11396_ok,t11397_ok,t11398_ok,t11399_ok]
  decide +kernel
end Pure12L85
