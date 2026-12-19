import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207114 : CertTree := (.conflictDup 0 3 8 10)
theorem t207114_ok : checkTreeNode 12 85 15 [2,1,14,8,11,7,6,10,12,5,4] [] [] t207114 = true := by
  decide +kernel
def t207113 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207113_ok : checkTreeNode 12 85 15 [2,1,0,8,11,7,6,10,12,5,4] [14] [] t207113 = true := by
  decide +kernel
def t199028 : CertTree := (.conflictDup 3 6 7 11)
theorem t199028_ok : checkTreeNode 12 85 14 [2,1,0,11,10,8,6,13,7,5,4] [] [] t199028 = true := by
  decide +kernel
def t199027 : CertTree := (.conflictDup 0 3 8 11)
theorem t199027_ok : checkTreeNode 12 85 14 [2,1,13,11,10,8,6,0,7,5,4] [] [] t199027 = true := by
  decide +kernel
def t199026 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199026_ok : checkTreeNode 12 85 14 [2,1,0,11,10,8,6,0,7,5,4] [13] [] t199026 = true := by
  decide +kernel
def t199025 : CertTree := (.conflictDup 3 6 7 11)
theorem t199025_ok : checkTreeNode 12 85 14 [2,1,0,10,11,8,6,13,7,5,4] [] [] t199025 = true := by
  decide +kernel
def t199024 : CertTree := (.conflictDup 0 3 8 11)
theorem t199024_ok : checkTreeNode 12 85 14 [2,1,13,10,11,8,6,0,7,5,4] [] [] t199024 = true := by
  decide +kernel
def t199023 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199023_ok : checkTreeNode 12 85 14 [2,1,0,10,11,8,6,0,7,5,4] [13] [] t199023 = true := by
  decide +kernel
def t199022 : CertTree := (.conflictDup 3 6 7 11)
theorem t199022_ok : checkTreeNode 12 85 14 [2,1,0,10,8,11,6,13,7,5,4] [] [] t199022 = true := by
  decide +kernel
def t199021 : CertTree := (.conflictDup 0 3 8 11)
theorem t199021_ok : checkTreeNode 12 85 14 [2,1,13,10,8,11,6,0,7,5,4] [] [] t199021 = true := by
  decide +kernel
def t199020 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199020_ok : checkTreeNode 12 85 14 [2,1,0,10,8,11,6,0,7,5,4] [13] [] t199020 = true := by
  decide +kernel
def t199019 : CertTree := (.conflictDup 3 6 7 11)
theorem t199019_ok : checkTreeNode 12 85 14 [2,1,0,8,10,11,6,13,7,5,4] [] [] t199019 = true := by
  decide +kernel
def t199018 : CertTree := (.conflictDup 0 3 8 11)
theorem t199018_ok : checkTreeNode 12 85 14 [2,1,13,8,10,11,6,0,7,5,4] [] [] t199018 = true := by
  decide +kernel
def t199017 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199017_ok : checkTreeNode 12 85 14 [2,1,0,8,10,11,6,0,7,5,4] [13] [] t199017 = true := by
  decide +kernel
def t199016 : CertTree := (.branch false t207113 [(2,t207114)])
theorem t199016_ok : checkTreeNode 12 85 14 [2,1,0,8,11,7,6,10,12,5,4] [] [] t199016 = true := by
  dsimp only [t199016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207113_ok,t207114_ok]
  decide +kernel
def t199015 : CertTree := (.conflictDup 0 3 8 10)
theorem t199015_ok : checkTreeNode 12 85 14 [2,1,13,10,7,8,6,12,11,5,4] [] [] t199015 = true := by
  decide +kernel
def t199014 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199014_ok : checkTreeNode 12 85 14 [2,1,0,10,7,8,6,12,11,5,4] [13] [] t199014 = true := by
  decide +kernel
def t180917 : CertTree := (.branch false t199026 [(2,t199027),(7,t199028)])
theorem t180917_ok : checkTreeNode 12 85 13 [2,1,0,11,10,8,6,0,7,5,4] [] [] t180917 = true := by
  dsimp only [t180917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199026_ok,t199027_ok,t199028_ok]
  decide +kernel
def t180916 : CertTree := (.branch false t199023 [(2,t199024),(7,t199025)])
theorem t180916_ok : checkTreeNode 12 85 13 [2,1,0,10,11,8,6,0,7,5,4] [] [] t180916 = true := by
  dsimp only [t180916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199023_ok,t199024_ok,t199025_ok]
  decide +kernel
def t180915 : CertTree := (.branch false t199020 [(2,t199021),(7,t199022)])
theorem t180915_ok : checkTreeNode 12 85 13 [2,1,0,10,8,11,6,0,7,5,4] [] [] t180915 = true := by
  dsimp only [t180915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199020_ok,t199021_ok,t199022_ok]
  decide +kernel
def t180914 : CertTree := (.branch false t199017 [(2,t199018),(7,t199019)])
theorem t180914_ok : checkTreeNode 12 85 13 [2,1,0,8,10,11,6,0,7,5,4] [] [] t180914 = true := by
  dsimp only [t180914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199017_ok,t199018_ok,t199019_ok]
  decide +kernel
def t180913 : CertTree := (.conflictDup 4 7 7 10)
theorem t180913_ok : checkTreeNode 12 85 13 [2,1,0,11,8,10,6,7,12,5,4] [] [] t180913 = true := by
  decide +kernel
def t180912 : CertTree := (.conflictDup 1 3 6 8)
theorem t180912_ok : checkTreeNode 12 85 13 [2,1,12,11,8,10,6,7,0,5,4] [] [] t180912 = true := by
  decide +kernel
def t180911 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180911_ok : checkTreeNode 12 85 13 [2,1,0,11,8,10,6,7,0,5,4] [12] [] t180911 = true := by
  decide +kernel
def t180910 : CertTree := (.conflictDup 5 7 8 10)
theorem t180910_ok : checkTreeNode 12 85 13 [2,1,0,10,8,11,6,7,12,5,4] [] [] t180910 = true := by
  decide +kernel
def t180909 : CertTree := (.conflictDup 1 3 6 8)
theorem t180909_ok : checkTreeNode 12 85 13 [2,1,12,10,8,11,6,7,0,5,4] [] [] t180909 = true := by
  decide +kernel
def t180908 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180908_ok : checkTreeNode 12 85 13 [2,1,0,10,8,11,6,7,0,5,4] [12] [] t180908 = true := by
  decide +kernel
def t180907 : CertTree := (.conflictDup 4 6 8 11)
theorem t180907_ok : checkTreeNode 12 85 13 [2,1,0,8,11,10,6,7,12,5,4] [] [] t180907 = true := by
  decide +kernel
def t180906 : CertTree := (.conflictDup 1 3 6 8)
theorem t180906_ok : checkTreeNode 12 85 13 [2,1,12,8,11,10,6,7,0,5,4] [] [] t180906 = true := by
  decide +kernel
def t180905 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180905_ok : checkTreeNode 12 85 13 [2,1,0,8,11,10,6,7,0,5,4] [12] [] t180905 = true := by
  decide +kernel
def t180904 : CertTree := (.conflictDup 4 6 8 11)
theorem t180904_ok : checkTreeNode 12 85 13 [2,1,0,8,10,11,6,7,12,5,4] [] [] t180904 = true := by
  decide +kernel
def t180903 : CertTree := (.conflictDup 1 3 6 8)
theorem t180903_ok : checkTreeNode 12 85 13 [2,1,12,8,10,11,6,7,0,5,4] [] [] t180903 = true := by
  decide +kernel
def t180902 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180902_ok : checkTreeNode 12 85 13 [2,1,0,8,10,11,6,7,0,5,4] [12] [] t180902 = true := by
  decide +kernel
def t180901 : CertTree := (.conflictDup 4 7 8 11)
theorem t180901_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,6,10,12,5,4] [] [] t180901 = true := by
  decide +kernel
def t180900 : CertTree := (.conflictDup 2 4 5 8)
theorem t180900_ok : checkTreeNode 12 85 13 [2,1,12,11,8,7,6,10,0,5,4] [] [] t180900 = true := by
  decide +kernel
def t180899 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180899_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,6,10,0,5,4] [12] [] t180899 = true := by
  decide +kernel
def t180898 : CertTree := (.conflictDup 3 5 6 8)
theorem t180898_ok : checkTreeNode 12 85 13 [2,1,0,10,8,7,6,12,11,5,4] [] [] t180898 = true := by
  decide +kernel
def t180897 : CertTree := (.conflictDup 1 3 5 7)
theorem t180897_ok : checkTreeNode 12 85 13 [2,1,12,10,8,7,6,0,11,5,4] [] [] t180897 = true := by
  decide +kernel
def t180896 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180896_ok : checkTreeNode 12 85 13 [2,1,0,10,8,7,6,0,11,5,4] [12] [] t180896 = true := by
  decide +kernel
def t180895 : CertTree := (.conflictDup 4 7 8 11)
theorem t180895_ok : checkTreeNode 12 85 13 [2,1,0,10,8,7,6,11,12,5,4] [] [] t180895 = true := by
  decide +kernel
def t180894 : CertTree := (.conflictDup 1 3 5 7)
theorem t180894_ok : checkTreeNode 12 85 13 [2,1,12,10,8,7,6,11,0,5,4] [] [] t180894 = true := by
  decide +kernel
def t180893 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180893_ok : checkTreeNode 12 85 13 [2,1,0,10,8,7,6,11,0,5,4] [12] [] t180893 = true := by
  decide +kernel
def t180892 : CertTree := (.conflictDup 4 6 8 11)
theorem t180892_ok : checkTreeNode 12 85 13 [2,1,0,8,12,7,6,11,10,5,4] [] [] t180892 = true := by
  decide +kernel
def t180891 : CertTree := (.conflictDup 0 3 8 10)
theorem t180891_ok : checkTreeNode 12 85 13 [2,1,12,8,0,7,6,11,10,5,4] [] [] t180891 = true := by
  decide +kernel
def t180890 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180890_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,6,11,10,5,4] [12] [] t180890 = true := by
  decide +kernel
def t180889 : CertTree := (.advance 5 7 t199016)
theorem t180889_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,6,10,12,5,4] [] [] t180889 = true := by
  dsimp only [t180889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199016_ok]
  decide +kernel
def t180888 : CertTree := (.conflictDup 0 4 5 8)
theorem t180888_ok : checkTreeNode 12 85 13 [2,1,12,8,11,7,6,10,0,5,4] [] [] t180888 = true := by
  decide +kernel
def t180887 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180887_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,6,10,0,5,4] [12] [] t180887 = true := by
  decide +kernel
def t180886 : CertTree := (.conflictDup 4 7 7 9)
theorem t180886_ok : checkTreeNode 12 85 13 [2,1,0,8,10,7,6,12,11,5,4] [] [] t180886 = true := by
  decide +kernel
def t180885 : CertTree := (.conflictDup 2 4 8 11)
theorem t180885_ok : checkTreeNode 12 85 13 [2,1,12,8,10,7,6,0,11,5,4] [] [] t180885 = true := by
  decide +kernel
def t180884 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180884_ok : checkTreeNode 12 85 13 [2,1,0,8,10,7,6,0,11,5,4] [12] [] t180884 = true := by
  decide +kernel
def t180883 : CertTree := (.conflictDup 4 6 8 10)
theorem t180883_ok : checkTreeNode 12 85 13 [2,1,0,11,7,10,6,8,12,5,4] [] [] t180883 = true := by
  decide +kernel
def t180882 : CertTree := (.conflictDup 1 4 5 8)
theorem t180882_ok : checkTreeNode 12 85 13 [2,1,12,11,7,10,6,8,0,5,4] [] [] t180882 = true := by
  decide +kernel
def t180881 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180881_ok : checkTreeNode 12 85 13 [2,1,0,11,7,10,6,8,0,5,4] [12] [] t180881 = true := by
  decide +kernel
def t180880 : CertTree := (.conflictDup 4 6 7 9)
theorem t180880_ok : checkTreeNode 12 85 13 [2,1,0,10,7,12,6,8,11,5,4] [] [] t180880 = true := by
  decide +kernel
def t180879 : CertTree := (.conflictDup 1 5 6 10)
theorem t180879_ok : checkTreeNode 12 85 13 [2,1,12,10,7,0,6,8,11,5,4] [] [] t180879 = true := by
  decide +kernel
def t180878 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180878_ok : checkTreeNode 12 85 13 [2,1,0,10,7,0,6,8,11,5,4] [12] [] t180878 = true := by
  decide +kernel
def t180877 : CertTree := (.conflictDup 4 7 8 11)
theorem t180877_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,6,10,12,5,4] [] [] t180877 = true := by
  decide +kernel
def t180876 : CertTree := (.conflictDup 1 4 5 8)
theorem t180876_ok : checkTreeNode 12 85 13 [2,1,12,11,7,8,6,10,0,5,4] [] [] t180876 = true := by
  decide +kernel
def t180875 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180875_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,6,10,0,5,4] [12] [] t180875 = true := by
  decide +kernel
def t180874 : CertTree := (.branch false t199014 [(2,t199015)])
theorem t180874_ok : checkTreeNode 12 85 13 [2,1,0,10,7,8,6,12,11,5,4] [] [] t180874 = true := by
  dsimp only [t180874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199014_ok,t199015_ok]
  decide +kernel
def t180873 : CertTree := (.conflictDup 0 3 4 6)
theorem t180873_ok : checkTreeNode 12 85 13 [2,1,12,10,7,8,6,0,11,5,4] [] [] t180873 = true := by
  decide +kernel
def t180872 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180872_ok : checkTreeNode 12 85 13 [2,1,0,10,7,8,6,0,11,5,4] [12] [] t180872 = true := by
  decide +kernel
def t180871 : CertTree := (.conflictDup 5 7 8 10)
theorem t180871_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,6,10,12,5,4] [] [] t180871 = true := by
  decide +kernel
def t180870 : CertTree := (.conflictDup 2 5 5 8)
theorem t180870_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,6,10,0,5,4] [] [] t180870 = true := by
  decide +kernel
def t180869 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180869_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,6,10,0,5,4] [12] [] t180869 = true := by
  decide +kernel
def t149829 : CertTree := (.conflictDup 4 6 7 9)
theorem t149829_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,6,11,7,5,4] [] [] t149829 = true := by
  decide +kernel
def t149828 : CertTree := (.advance 8 10 t180917)
theorem t149828_ok : checkTreeNode 12 85 12 [2,1,0,11,10,8,6,0,7,5,4] [] [] t149828 = true := by
  dsimp only [t149828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180917_ok]
  decide +kernel
def t149827 : CertTree := (.conflictDup 1 3 8 10)
theorem t149827_ok : checkTreeNode 12 85 12 [2,1,11,0,10,8,6,0,7,5,4] [] [] t149827 = true := by
  decide +kernel
def t149826 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t149826_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,6,0,7,5,4] [11] [] t149826 = true := by
  decide +kernel
def t149825 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t149825_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,6,11,7,5,4] [] [] t149825 = true := by
  decide +kernel
def t149824 : CertTree := (.advance 8 10 t180916)
theorem t149824_ok : checkTreeNode 12 85 12 [2,1,0,10,11,8,6,0,7,5,4] [] [] t149824 = true := by
  dsimp only [t149824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180916_ok]
  decide +kernel
def t149823 : CertTree := (.conflictDup 1 3 8 10)
theorem t149823_ok : checkTreeNode 12 85 12 [2,1,11,10,0,8,6,0,7,5,4] [] [] t149823 = true := by
  decide +kernel
def t149822 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149822_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,6,0,7,5,4] [11] [] t149822 = true := by
  decide +kernel
def t149821 : CertTree := (.conflictDup 3 5 7 9)
theorem t149821_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,6,11,7,5,4] [] [] t149821 = true := by
  decide +kernel
def t149820 : CertTree := (.advance 8 10 t180915)
theorem t149820_ok : checkTreeNode 12 85 12 [2,1,0,10,8,11,6,0,7,5,4] [] [] t149820 = true := by
  dsimp only [t149820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180915_ok]
  decide +kernel
def t149819 : CertTree := (.conflictDup 1 3 8 10)
theorem t149819_ok : checkTreeNode 12 85 12 [2,1,11,10,8,0,6,0,7,5,4] [] [] t149819 = true := by
  decide +kernel
def t149818 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149818_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,6,0,7,5,4] [11] [] t149818 = true := by
  decide +kernel
def t149817 : CertTree := (.conflictDup 3 5 7 9)
theorem t149817_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,6,11,7,5,4] [] [] t149817 = true := by
  decide +kernel
def t149816 : CertTree := (.advance 8 10 t180914)
theorem t149816_ok : checkTreeNode 12 85 12 [2,1,0,8,10,11,6,0,7,5,4] [] [] t149816 = true := by
  dsimp only [t149816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180914_ok]
  decide +kernel
def t149815 : CertTree := (.conflictDup 1 3 8 10)
theorem t149815_ok : checkTreeNode 12 85 12 [2,1,11,8,10,0,6,0,7,5,4] [] [] t149815 = true := by
  decide +kernel
def t149814 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149814_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,6,0,7,5,4] [11] [] t149814 = true := by
  decide +kernel
def t149813 : CertTree := (.conflictDup 4 6 7 9)
theorem t149813_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,6,7,11,5,4] [] [] t149813 = true := by
  decide +kernel
def t149812 : CertTree := (.conflictDup 3 5 5 8)
theorem t149812_ok : checkTreeNode 12 85 12 [2,1,0,11,10,8,6,7,0,5,4] [] [] t149812 = true := by
  decide +kernel
def t149811 : CertTree := (.conflictDup 0 3 5 7)
theorem t149811_ok : checkTreeNode 12 85 12 [2,1,11,0,10,8,6,7,0,5,4] [] [] t149811 = true := by
  decide +kernel
def t149810 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149810_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,6,7,0,5,4] [11] [] t149810 = true := by
  decide +kernel
def t149809 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t149809_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,6,7,11,5,4] [] [] t149809 = true := by
  decide +kernel
def t149808 : CertTree := (.conflictDup 3 5 5 8)
theorem t149808_ok : checkTreeNode 12 85 12 [2,1,0,10,11,8,6,7,0,5,4] [] [] t149808 = true := by
  decide +kernel
def t149807 : CertTree := (.conflictDup 2 4 5 8)
theorem t149807_ok : checkTreeNode 12 85 12 [2,1,11,10,0,8,6,7,0,5,4] [] [] t149807 = true := by
  decide +kernel
def t149806 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149806_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,6,7,0,5,4] [11] [] t149806 = true := by
  decide +kernel
def t149805 : CertTree := (.conflictDup 4 6 8 11)
theorem t149805_ok : checkTreeNode 12 85 12 [2,1,0,0,8,11,6,7,10,5,4] [] [] t149805 = true := by
  decide +kernel
def t149804 : CertTree := (.conflictDup 3 5 8 11)
theorem t149804_ok : checkTreeNode 12 85 12 [2,1,0,11,8,0,6,7,10,5,4] [] [] t149804 = true := by
  decide +kernel
def t149803 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t149803_ok : checkTreeNode 12 85 12 [2,1,11,0,8,0,6,7,10,5,4] [] [] t149803 = true := by
  decide +kernel
def t149802 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149802_ok : checkTreeNode 12 85 12 [2,1,0,0,8,0,6,7,10,5,4] [11] [] t149802 = true := by
  decide +kernel
def t149801 : CertTree := (.conflictDup 5 7 8 10)
theorem t149801_ok : checkTreeNode 12 85 12 [2,1,0,0,8,10,6,7,11,5,4] [] [] t149801 = true := by
  decide +kernel
def t149800 : CertTree := (.branch false t180911 [(2,t180912),(8,t180913)])
theorem t149800_ok : checkTreeNode 12 85 12 [2,1,0,11,8,10,6,7,0,5,4] [] [] t149800 = true := by
  dsimp only [t149800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180911_ok,t180912_ok,t180913_ok]
  decide +kernel
def t149799 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t149799_ok : checkTreeNode 12 85 12 [2,1,11,0,8,10,6,7,0,5,4] [] [] t149799 = true := by
  decide +kernel
def t149798 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149798_ok : checkTreeNode 12 85 12 [2,1,0,0,8,10,6,7,0,5,4] [11] [] t149798 = true := by
  decide +kernel
def t149797 : CertTree := (.conflictDup 3 5 7 9)
theorem t149797_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,6,7,11,5,4] [] [] t149797 = true := by
  decide +kernel
def t149796 : CertTree := (.branch false t180908 [(2,t180909),(8,t180910)])
theorem t149796_ok : checkTreeNode 12 85 12 [2,1,0,10,8,11,6,7,0,5,4] [] [] t149796 = true := by
  dsimp only [t149796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180908_ok,t180909_ok,t180910_ok]
  decide +kernel
def t149795 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t149795_ok : checkTreeNode 12 85 12 [2,1,11,10,8,0,6,7,0,5,4] [] [] t149795 = true := by
  decide +kernel
def t149794 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149794_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,6,7,0,5,4] [11] [] t149794 = true := by
  decide +kernel
def t149793 : CertTree := (.conflictDup 5 7 8 10)
theorem t149793_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,6,7,11,5,4] [] [] t149793 = true := by
  decide +kernel
def t149792 : CertTree := (.branch false t180905 [(2,t180906),(8,t180907)])
theorem t149792_ok : checkTreeNode 12 85 12 [2,1,0,8,11,10,6,7,0,5,4] [] [] t149792 = true := by
  dsimp only [t149792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180905_ok,t180906_ok,t180907_ok]
  decide +kernel
def t149791 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t149791_ok : checkTreeNode 12 85 12 [2,1,11,8,0,10,6,7,0,5,4] [] [] t149791 = true := by
  decide +kernel
def t149790 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149790_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,6,7,0,5,4] [11] [] t149790 = true := by
  decide +kernel
def t149789 : CertTree := (.conflictDup 3 5 7 9)
theorem t149789_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,6,7,11,5,4] [] [] t149789 = true := by
  decide +kernel
def t149788 : CertTree := (.branch false t180902 [(2,t180903),(8,t180904)])
theorem t149788_ok : checkTreeNode 12 85 12 [2,1,0,8,10,11,6,7,0,5,4] [] [] t149788 = true := by
  dsimp only [t149788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180902_ok,t180903_ok,t180904_ok]
  decide +kernel
def t149787 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t149787_ok : checkTreeNode 12 85 12 [2,1,11,8,10,0,6,7,0,5,4] [] [] t149787 = true := by
  decide +kernel
def t149786 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149786_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,6,7,0,5,4] [11] [] t149786 = true := by
  decide +kernel
def t149785 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t149785_ok : checkTreeNode 12 85 12 [2,1,0,0,10,7,6,8,11,5,4] [] [] t149785 = true := by
  decide +kernel
def t149784 : CertTree := (.conflictDup 3 5 5 8)
theorem t149784_ok : checkTreeNode 12 85 12 [2,1,0,11,10,7,6,8,0,5,4] [] [] t149784 = true := by
  decide +kernel
def t149783 : CertTree := (.conflictDup 0 3 6 8)
theorem t149783_ok : checkTreeNode 12 85 12 [2,1,11,0,10,7,6,8,0,5,4] [] [] t149783 = true := by
  decide +kernel
def t149782 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149782_ok : checkTreeNode 12 85 12 [2,1,0,0,10,7,6,8,0,5,4] [11] [] t149782 = true := by
  decide +kernel
def t149781 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t149781_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,6,8,11,5,4] [] [] t149781 = true := by
  decide +kernel
def t149780 : CertTree := (.conflictDup 3 5 5 8)
theorem t149780_ok : checkTreeNode 12 85 12 [2,1,0,10,11,7,6,8,0,5,4] [] [] t149780 = true := by
  decide +kernel
def t149779 : CertTree := (.conflictDup 0 3 6 8)
theorem t149779_ok : checkTreeNode 12 85 12 [2,1,11,10,0,7,6,8,0,5,4] [] [] t149779 = true := by
  decide +kernel
def t149778 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149778_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,6,8,0,5,4] [11] [] t149778 = true := by
  decide +kernel
def t149777 : CertTree := (.conflictDup 6 8 8 10)
theorem t149777_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,6,10,11,5,4] [] [] t149777 = true := by
  decide +kernel
def t149776 : CertTree := (.branch false t180899 [(2,t180900),(8,t180901)])
theorem t149776_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,6,10,0,5,4] [] [] t149776 = true := by
  dsimp only [t149776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180899_ok,t180900_ok,t180901_ok]
  decide +kernel
def t149775 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t149775_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,6,10,0,5,4] [] [] t149775 = true := by
  decide +kernel
def t149774 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149774_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,6,10,0,5,4] [11] [] t149774 = true := by
  decide +kernel
def t149773 : CertTree := (.branch false t180896 [(2,t180897),(7,t180898)])
theorem t149773_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,6,0,11,5,4] [] [] t149773 = true := by
  dsimp only [t149773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180896_ok,t180897_ok,t180898_ok]
  decide +kernel
def t149772 : CertTree := (.branch false t180893 [(2,t180894),(8,t180895)])
theorem t149772_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,6,11,0,5,4] [] [] t149772 = true := by
  dsimp only [t149772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180893_ok,t180894_ok,t180895_ok]
  decide +kernel
def t149771 : CertTree := (.conflictDup 2 4 4 7)
theorem t149771_ok : checkTreeNode 12 85 12 [2,1,11,10,8,7,6,0,0,5,4] [] [] t149771 = true := by
  decide +kernel
def t149770 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149770_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,6,0,0,5,4] [11] [] t149770 = true := by
  decide +kernel
def t149769 : CertTree := (.branch false t180890 [(2,t180891),(4,t180892)])
theorem t149769_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,6,11,10,5,4] [] [] t149769 = true := by
  dsimp only [t149769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180890_ok,t180891_ok,t180892_ok]
  decide +kernel
def t149768 : CertTree := (.conflictDup 3 5 8 11)
theorem t149768_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,6,0,10,5,4] [] [] t149768 = true := by
  decide +kernel
def t149767 : CertTree := (.conflictDup 2 4 8 11)
theorem t149767_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,6,0,10,5,4] [] [] t149767 = true := by
  decide +kernel
def t149766 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149766_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,6,0,10,5,4] [11] [] t149766 = true := by
  decide +kernel
def t149765 : CertTree := (.conflictDup 6 8 8 10)
theorem t149765_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,6,10,11,5,4] [] [] t149765 = true := by
  decide +kernel
def t149764 : CertTree := (.branch false t180887 [(2,t180888),(8,t180889)])
theorem t149764_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,6,10,0,5,4] [] [] t149764 = true := by
  dsimp only [t149764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180887_ok,t180888_ok,t180889_ok]
  decide +kernel
def t149763 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t149763_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,6,10,0,5,4] [] [] t149763 = true := by
  decide +kernel
def t149762 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149762_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,6,10,0,5,4] [11] [] t149762 = true := by
  decide +kernel
def t149761 : CertTree := (.branch false t180884 [(2,t180885),(7,t180886)])
theorem t149761_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,6,0,11,5,4] [] [] t149761 = true := by
  dsimp only [t149761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180884_ok,t180885_ok,t180886_ok]
  decide +kernel
def t149760 : CertTree := (.conflictDup 4 6 6 8)
theorem t149760_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,6,11,0,5,4] [] [] t149760 = true := by
  decide +kernel
def t149759 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t149759_ok : checkTreeNode 12 85 12 [2,1,11,8,10,7,6,0,0,5,4] [] [] t149759 = true := by
  decide +kernel
def t149758 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149758_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,6,0,0,5,4] [11] [] t149758 = true := by
  decide +kernel
def t149757 : CertTree := (.conflictDup 5 7 8 11)
theorem t149757_ok : checkTreeNode 12 85 12 [2,1,0,0,7,11,6,10,8,5,4] [] [] t149757 = true := by
  decide +kernel
def t149756 : CertTree := (.conflictDup 3 5 7 9)
theorem t149756_ok : checkTreeNode 12 85 12 [2,1,0,11,7,0,6,10,8,5,4] [] [] t149756 = true := by
  decide +kernel
def t149755 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t149755_ok : checkTreeNode 12 85 12 [2,1,11,0,7,0,6,10,8,5,4] [] [] t149755 = true := by
  decide +kernel
def t149754 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149754_ok : checkTreeNode 12 85 12 [2,1,0,0,7,0,6,10,8,5,4] [11] [] t149754 = true := by
  decide +kernel
def t149753 : CertTree := (.conflictDup 4 6 7 9)
theorem t149753_ok : checkTreeNode 12 85 12 [2,1,0,0,7,11,6,8,10,5,4] [] [] t149753 = true := by
  decide +kernel
def t149752 : CertTree := (.conflictDup 3 5 7 9)
theorem t149752_ok : checkTreeNode 12 85 12 [2,1,0,11,7,0,6,8,10,5,4] [] [] t149752 = true := by
  decide +kernel
def t149751 : CertTree := (.conflictDup 0 3 6 8)
theorem t149751_ok : checkTreeNode 12 85 12 [2,1,11,0,7,0,6,8,10,5,4] [] [] t149751 = true := by
  decide +kernel
def t149750 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149750_ok : checkTreeNode 12 85 12 [2,1,0,0,7,0,6,8,10,5,4] [11] [] t149750 = true := by
  decide +kernel
def t149749 : CertTree := (.conflictDup 5 7 8 10)
theorem t149749_ok : checkTreeNode 12 85 12 [2,1,0,0,7,10,6,8,11,5,4] [] [] t149749 = true := by
  decide +kernel
def t149748 : CertTree := (.branch false t180881 [(2,t180882),(8,t180883)])
theorem t149748_ok : checkTreeNode 12 85 12 [2,1,0,11,7,10,6,8,0,5,4] [] [] t149748 = true := by
  dsimp only [t149748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180881_ok,t180882_ok,t180883_ok]
  decide +kernel
def t149747 : CertTree := (.conflictDup 0 3 6 8)
theorem t149747_ok : checkTreeNode 12 85 12 [2,1,11,0,7,10,6,8,0,5,4] [] [] t149747 = true := by
  decide +kernel
def t149746 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149746_ok : checkTreeNode 12 85 12 [2,1,0,0,7,10,6,8,0,5,4] [11] [] t149746 = true := by
  decide +kernel
def t149745 : CertTree := (.branch false t180878 [(2,t180879),(5,t180880)])
theorem t149745_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,6,8,11,5,4] [] [] t149745 = true := by
  dsimp only [t149745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180878_ok,t180879_ok,t180880_ok]
  decide +kernel
def t149744 : CertTree := (.conflictDup 3 5 5 7)
theorem t149744_ok : checkTreeNode 12 85 12 [2,1,0,10,7,11,6,8,0,5,4] [] [] t149744 = true := by
  decide +kernel
def t149743 : CertTree := (.conflictDup 0 3 6 8)
theorem t149743_ok : checkTreeNode 12 85 12 [2,1,11,10,7,0,6,8,0,5,4] [] [] t149743 = true := by
  decide +kernel
def t149742 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149742_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,6,8,0,5,4] [11] [] t149742 = true := by
  decide +kernel
def t149741 : CertTree := (.conflictDup 6 8 8 10)
theorem t149741_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,6,10,11,5,4] [] [] t149741 = true := by
  decide +kernel
def t149740 : CertTree := (.branch false t180875 [(2,t180876),(8,t180877)])
theorem t149740_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,6,10,0,5,4] [] [] t149740 = true := by
  dsimp only [t149740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180875_ok,t180876_ok,t180877_ok]
  decide +kernel
def t149739 : CertTree := (.conflictDup 0 3 5 7)
theorem t149739_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,6,10,0,5,4] [] [] t149739 = true := by
  decide +kernel
def t149738 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149738_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,6,10,0,5,4] [11] [] t149738 = true := by
  decide +kernel
def t149737 : CertTree := (.branch false t180872 [(2,t180873),(7,t180874)])
theorem t149737_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,6,0,11,5,4] [] [] t149737 = true := by
  dsimp only [t149737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180872_ok,t180873_ok,t180874_ok]
  decide +kernel
def t149736 : CertTree := (.conflictDup 3 5 6 8)
theorem t149736_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,6,11,0,5,4] [] [] t149736 = true := by
  decide +kernel
def t149735 : CertTree := (.conflictDup 0 3 5 7)
theorem t149735_ok : checkTreeNode 12 85 12 [2,1,11,10,7,8,6,0,0,5,4] [] [] t149735 = true := by
  decide +kernel
def t149734 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149734_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,6,0,0,5,4] [11] [] t149734 = true := by
  decide +kernel
def t149733 : CertTree := (.conflictDup 6 8 8 10)
theorem t149733_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,6,10,11,5,4] [] [] t149733 = true := by
  decide +kernel
def t149732 : CertTree := (.branch false t180869 [(2,t180870),(8,t180871)])
theorem t149732_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,6,10,0,5,4] [] [] t149732 = true := by
  dsimp only [t149732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180869_ok,t180870_ok,t180871_ok]
  decide +kernel
def t149731 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t149731_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,6,10,0,5,4] [] [] t149731 = true := by
  decide +kernel
def t149730 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149730_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,6,10,0,5,4] [11] [] t149730 = true := by
  decide +kernel
def t149729 : CertTree := (.conflictDup 5 7 8 10)
theorem t149729_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,6,0,11,5,4] [] [] t149729 = true := by
  decide +kernel
def t149728 : CertTree := (.conflictDup 4 6 6 8)
theorem t149728_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,6,11,0,5,4] [] [] t149728 = true := by
  decide +kernel
def t149727 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t149727_ok : checkTreeNode 12 85 12 [2,1,11,8,7,10,6,0,0,5,4] [] [] t149727 = true := by
  decide +kernel
def t149726 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149726_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,6,0,0,5,4] [11] [] t149726 = true := by
  decide +kernel
def t110466 : CertTree := (.conflictDup 6 8 8 11)
theorem t110466_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,6,10,7,5,4] [] [] t110466 = true := by
  decide +kernel
def t110465 : CertTree := (.branch false t149826 [(2,t149827),(3,t149828),(7,t149829)])
theorem t110465_ok : checkTreeNode 12 85 11 [2,1,0,0,10,8,6,0,7,5,4] [] [] t110465 = true := by
  dsimp only [t110465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149826_ok,t149827_ok,t149828_ok,t149829_ok]
  decide +kernel
def t110464 : CertTree := (.branch false t149822 [(2,t149823),(4,t149824),(7,t149825)])
theorem t110464_ok : checkTreeNode 12 85 11 [2,1,0,10,0,8,6,0,7,5,4] [] [] t110464 = true := by
  dsimp only [t110464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149822_ok,t149823_ok,t149824_ok,t149825_ok]
  decide +kernel
def t110463 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t110463_ok : checkTreeNode 12 85 11 [2,1,10,0,0,8,6,0,7,5,4] [] [] t110463 = true := by
  decide +kernel
def t110462 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t110462_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,6,0,7,5,4] [10] [] t110462 = true := by
  decide +kernel
def t110461 : CertTree := (.conflictDup 6 8 8 11)
theorem t110461_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,6,10,7,5,4] [] [] t110461 = true := by
  decide +kernel
def t110460 : CertTree := (.conflictDup 5 7 8 11)
theorem t110460_ok : checkTreeNode 12 85 11 [2,1,0,0,8,10,6,0,7,5,4] [] [] t110460 = true := by
  decide +kernel
def t110459 : CertTree := (.branch false t149818 [(2,t149819),(5,t149820),(7,t149821)])
theorem t110459_ok : checkTreeNode 12 85 11 [2,1,0,10,8,0,6,0,7,5,4] [] [] t110459 = true := by
  dsimp only [t110459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149818_ok,t149819_ok,t149820_ok,t149821_ok]
  decide +kernel
def t110458 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t110458_ok : checkTreeNode 12 85 11 [2,1,10,0,8,0,6,0,7,5,4] [] [] t110458 = true := by
  decide +kernel
def t110457 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110457_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,6,0,7,5,4] [10] [] t110457 = true := by
  decide +kernel
def t110456 : CertTree := (.conflictDup 6 8 8 11)
theorem t110456_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,6,10,7,5,4] [] [] t110456 = true := by
  decide +kernel
def t110455 : CertTree := (.conflictDup 5 7 8 11)
theorem t110455_ok : checkTreeNode 12 85 11 [2,1,0,8,0,10,6,0,7,5,4] [] [] t110455 = true := by
  decide +kernel
def t110454 : CertTree := (.branch false t149814 [(2,t149815),(5,t149816),(7,t149817)])
theorem t110454_ok : checkTreeNode 12 85 11 [2,1,0,8,10,0,6,0,7,5,4] [] [] t110454 = true := by
  dsimp only [t110454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149814_ok,t149815_ok,t149816_ok,t149817_ok]
  decide +kernel
def t110453 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t110453_ok : checkTreeNode 12 85 11 [2,1,10,8,0,0,6,0,7,5,4] [] [] t110453 = true := by
  decide +kernel
def t110452 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110452_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,6,0,7,5,4] [10] [] t110452 = true := by
  decide +kernel
def t110451 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t110451_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,6,7,10,5,4] [] [] t110451 = true := by
  decide +kernel
def t110450 : CertTree := (.branch false t149810 [(2,t149811),(3,t149812),(8,t149813)])
theorem t110450_ok : checkTreeNode 12 85 11 [2,1,0,0,10,8,6,7,0,5,4] [] [] t110450 = true := by
  dsimp only [t110450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149810_ok,t149811_ok,t149812_ok,t149813_ok]
  decide +kernel
def t110449 : CertTree := (.branch false t149806 [(2,t149807),(4,t149808),(8,t149809)])
theorem t110449_ok : checkTreeNode 12 85 11 [2,1,0,10,0,8,6,7,0,5,4] [] [] t110449 = true := by
  dsimp only [t110449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149806_ok,t149807_ok,t149808_ok,t149809_ok]
  decide +kernel
def t110448 : CertTree := (.conflictDup 0 3 6 8)
theorem t110448_ok : checkTreeNode 12 85 11 [2,1,10,0,0,8,6,7,0,5,4] [] [] t110448 = true := by
  decide +kernel
def t110447 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t110447_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,6,7,0,5,4] [10] [] t110447 = true := by
  decide +kernel
def t110446 : CertTree := (.branch false t149802 [(2,t149803),(3,t149804),(5,t149805)])
theorem t110446_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,6,7,10,5,4] [] [] t110446 = true := by
  dsimp only [t110446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149802_ok,t149803_ok,t149804_ok,t149805_ok]
  decide +kernel
def t110445 : CertTree := (.branch false t149798 [(2,t149799),(3,t149800),(8,t149801)])
theorem t110445_ok : checkTreeNode 12 85 11 [2,1,0,0,8,10,6,7,0,5,4] [] [] t110445 = true := by
  dsimp only [t110445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149798_ok,t149799_ok,t149800_ok,t149801_ok]
  decide +kernel
def t110444 : CertTree := (.branch false t149794 [(2,t149795),(5,t149796),(8,t149797)])
theorem t110444_ok : checkTreeNode 12 85 11 [2,1,0,10,8,0,6,7,0,5,4] [] [] t110444 = true := by
  dsimp only [t110444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149794_ok,t149795_ok,t149796_ok,t149797_ok]
  decide +kernel
def t110443 : CertTree := (.conflictDup 0 3 6 8)
theorem t110443_ok : checkTreeNode 12 85 11 [2,1,10,0,8,0,6,7,0,5,4] [] [] t110443 = true := by
  decide +kernel
def t110442 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110442_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,6,7,0,5,4] [10] [] t110442 = true := by
  decide +kernel
def t110441 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t110441_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,6,7,10,5,4] [] [] t110441 = true := by
  decide +kernel
def t110440 : CertTree := (.branch false t149790 [(2,t149791),(4,t149792),(8,t149793)])
theorem t110440_ok : checkTreeNode 12 85 11 [2,1,0,8,0,10,6,7,0,5,4] [] [] t110440 = true := by
  dsimp only [t110440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149790_ok,t149791_ok,t149792_ok,t149793_ok]
  decide +kernel
def t110439 : CertTree := (.branch false t149786 [(2,t149787),(5,t149788),(8,t149789)])
theorem t110439_ok : checkTreeNode 12 85 11 [2,1,0,8,10,0,6,7,0,5,4] [] [] t110439 = true := by
  dsimp only [t110439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149786_ok,t149787_ok,t149788_ok,t149789_ok]
  decide +kernel
def t110438 : CertTree := (.conflictDup 0 3 6 8)
theorem t110438_ok : checkTreeNode 12 85 11 [2,1,10,8,0,0,6,7,0,5,4] [] [] t110438 = true := by
  decide +kernel
def t110437 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110437_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,6,7,0,5,4] [10] [] t110437 = true := by
  decide +kernel
def t110436 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t110436_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,6,8,10,5,4] [] [] t110436 = true := by
  decide +kernel
def t110435 : CertTree := (.branch false t149782 [(2,t149783),(3,t149784),(8,t149785)])
theorem t110435_ok : checkTreeNode 12 85 11 [2,1,0,0,10,7,6,8,0,5,4] [] [] t110435 = true := by
  dsimp only [t110435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149782_ok,t149783_ok,t149784_ok,t149785_ok]
  decide +kernel
def t110434 : CertTree := (.branch false t149778 [(2,t149779),(4,t149780),(8,t149781)])
theorem t110434_ok : checkTreeNode 12 85 11 [2,1,0,10,0,7,6,8,0,5,4] [] [] t110434 = true := by
  dsimp only [t110434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149778_ok,t149779_ok,t149780_ok,t149781_ok]
  decide +kernel
def t110433 : CertTree := (.conflictDup 0 3 5 7)
theorem t110433_ok : checkTreeNode 12 85 11 [2,1,10,0,0,7,6,8,0,5,4] [] [] t110433 = true := by
  decide +kernel
def t110432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t110432_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,6,8,0,5,4] [10] [] t110432 = true := by
  decide +kernel
def t110431 : CertTree := (.conflictDup 4 6 8 10)
theorem t110431_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,6,0,10,5,4] [] [] t110431 = true := by
  decide +kernel
def t110430 : CertTree := (.branch false t149774 [(2,t149775),(3,t149776),(8,t149777)])
theorem t110430_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,6,10,0,5,4] [] [] t110430 = true := by
  dsimp only [t110430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149774_ok,t149775_ok,t149776_ok,t149777_ok]
  decide +kernel
def t110429 : CertTree := (.branch false t149770 [(2,t149771),(7,t149772),(8,t149773)])
theorem t110429_ok : checkTreeNode 12 85 11 [2,1,0,10,8,7,6,0,0,5,4] [] [] t110429 = true := by
  dsimp only [t110429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149770_ok,t149771_ok,t149772_ok,t149773_ok]
  decide +kernel
def t110428 : CertTree := (.conflictDup 0 3 5 7)
theorem t110428_ok : checkTreeNode 12 85 11 [2,1,10,0,8,7,6,0,0,5,4] [] [] t110428 = true := by
  decide +kernel
def t110427 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110427_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,6,0,0,5,4] [10] [] t110427 = true := by
  decide +kernel
def t110426 : CertTree := (.branch false t149766 [(2,t149767),(4,t149768),(7,t149769)])
theorem t110426_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,6,0,10,5,4] [] [] t110426 = true := by
  dsimp only [t110426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149766_ok,t149767_ok,t149768_ok,t149769_ok]
  decide +kernel
def t110425 : CertTree := (.branch false t149762 [(2,t149763),(4,t149764),(8,t149765)])
theorem t110425_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,6,10,0,5,4] [] [] t110425 = true := by
  dsimp only [t110425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149762_ok,t149763_ok,t149764_ok,t149765_ok]
  decide +kernel
def t110424 : CertTree := (.branch false t149758 [(2,t149759),(7,t149760),(8,t149761)])
theorem t110424_ok : checkTreeNode 12 85 11 [2,1,0,8,10,7,6,0,0,5,4] [] [] t110424 = true := by
  dsimp only [t110424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149758_ok,t149759_ok,t149760_ok,t149761_ok]
  decide +kernel
def t110423 : CertTree := (.conflictDup 0 3 5 7)
theorem t110423_ok : checkTreeNode 12 85 11 [2,1,10,8,0,7,6,0,0,5,4] [] [] t110423 = true := by
  decide +kernel
def t110422 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110422_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,6,0,0,5,4] [10] [] t110422 = true := by
  decide +kernel
def t110421 : CertTree := (.branch false t149754 [(2,t149755),(3,t149756),(5,t149757)])
theorem t110421_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,6,10,8,5,4] [] [] t110421 = true := by
  dsimp only [t110421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149754_ok,t149755_ok,t149756_ok,t149757_ok]
  decide +kernel
def t110420 : CertTree := (.conflictDup 4 6 8 11)
theorem t110420_ok : checkTreeNode 12 85 11 [2,1,0,0,7,10,6,0,8,5,4] [] [] t110420 = true := by
  decide +kernel
def t110419 : CertTree := (.conflictDup 3 5 8 11)
theorem t110419_ok : checkTreeNode 12 85 11 [2,1,0,10,7,0,6,0,8,5,4] [] [] t110419 = true := by
  decide +kernel
def t110418 : CertTree := (.conflictDup 0 3 8 10)
theorem t110418_ok : checkTreeNode 12 85 11 [2,1,10,0,7,0,6,0,8,5,4] [] [] t110418 = true := by
  decide +kernel
def t110417 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110417_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,6,0,8,5,4] [10] [] t110417 = true := by
  decide +kernel
def t110416 : CertTree := (.branch false t149750 [(2,t149751),(3,t149752),(5,t149753)])
theorem t110416_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,6,8,10,5,4] [] [] t110416 = true := by
  dsimp only [t110416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149750_ok,t149751_ok,t149752_ok,t149753_ok]
  decide +kernel
def t110415 : CertTree := (.branch false t149746 [(2,t149747),(3,t149748),(8,t149749)])
theorem t110415_ok : checkTreeNode 12 85 11 [2,1,0,0,7,10,6,8,0,5,4] [] [] t110415 = true := by
  dsimp only [t110415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149746_ok,t149747_ok,t149748_ok,t149749_ok]
  decide +kernel
def t110414 : CertTree := (.branch false t149742 [(2,t149743),(5,t149744),(8,t149745)])
theorem t110414_ok : checkTreeNode 12 85 11 [2,1,0,10,7,0,6,8,0,5,4] [] [] t110414 = true := by
  dsimp only [t110414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149742_ok,t149743_ok,t149744_ok,t149745_ok]
  decide +kernel
def t110413 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t110413_ok : checkTreeNode 12 85 11 [2,1,10,0,7,0,6,8,0,5,4] [] [] t110413 = true := by
  decide +kernel
def t110412 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110412_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,6,8,0,5,4] [10] [] t110412 = true := by
  decide +kernel
def t110411 : CertTree := (.conflictDup 4 6 8 10)
theorem t110411_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,6,0,10,5,4] [] [] t110411 = true := by
  decide +kernel
def t110410 : CertTree := (.branch false t149738 [(2,t149739),(3,t149740),(8,t149741)])
theorem t110410_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,6,10,0,5,4] [] [] t110410 = true := by
  dsimp only [t110410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149738_ok,t149739_ok,t149740_ok,t149741_ok]
  decide +kernel
def t110409 : CertTree := (.branch false t149734 [(2,t149735),(7,t149736),(8,t149737)])
theorem t110409_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,6,0,0,5,4] [] [] t110409 = true := by
  dsimp only [t110409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149734_ok,t149735_ok,t149736_ok,t149737_ok]
  decide +kernel
def t110408 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t110408_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,6,0,0,5,4] [] [] t110408 = true := by
  decide +kernel
def t110407 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110407_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,6,0,0,5,4] [10] [] t110407 = true := by
  decide +kernel
def t110406 : CertTree := (.conflictDup 3 5 8 10)
theorem t110406_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,6,0,10,5,4] [] [] t110406 = true := by
  decide +kernel
def t110405 : CertTree := (.branch false t149730 [(2,t149731),(5,t149732),(8,t149733)])
theorem t110405_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,6,10,0,5,4] [] [] t110405 = true := by
  dsimp only [t110405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149730_ok,t149731_ok,t149732_ok,t149733_ok]
  decide +kernel
def t110404 : CertTree := (.branch false t149726 [(2,t149727),(7,t149728),(8,t149729)])
theorem t110404_ok : checkTreeNode 12 85 11 [2,1,0,8,7,10,6,0,0,5,4] [] [] t110404 = true := by
  dsimp only [t110404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149726_ok,t149727_ok,t149728_ok,t149729_ok]
  decide +kernel
def t110403 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t110403_ok : checkTreeNode 12 85 11 [2,1,10,8,7,0,6,0,0,5,4] [] [] t110403 = true := by
  decide +kernel
def t110402 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110402_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,6,0,0,5,4] [10] [] t110402 = true := by
  decide +kernel
def t72453 : CertTree := (.branch false t110462 [(2,t110463),(3,t110464),(4,t110465),(7,t110466)])
theorem t72453_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,6,0,7,5,4] [] [] t72453 = true := by
  dsimp only [t72453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110462_ok,t110463_ok,t110464_ok,t110465_ok,t110466_ok]
  decide +kernel
def t72452 : CertTree := (.branch false t110457 [(2,t110458),(3,t110459),(5,t110460),(7,t110461)])
theorem t72452_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,6,0,7,5,4] [] [] t72452 = true := by
  dsimp only [t72452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110457_ok,t110458_ok,t110459_ok,t110460_ok,t110461_ok]
  decide +kernel
def t72451 : CertTree := (.branch false t110452 [(2,t110453),(4,t110454),(5,t110455),(7,t110456)])
theorem t72451_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,6,0,7,5,4] [] [] t72451 = true := by
  dsimp only [t72451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110452_ok,t110453_ok,t110454_ok,t110455_ok,t110456_ok]
  decide +kernel
def t72450 : CertTree := (.branch false t110447 [(2,t110448),(3,t110449),(4,t110450),(8,t110451)])
theorem t72450_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,6,7,0,5,4] [] [] t72450 = true := by
  dsimp only [t72450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110447_ok,t110448_ok,t110449_ok,t110450_ok,t110451_ok]
  decide +kernel
def t72449 : CertTree := (.branch false t110442 [(2,t110443),(3,t110444),(5,t110445),(8,t110446)])
theorem t72449_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,6,7,0,5,4] [] [] t72449 = true := by
  dsimp only [t72449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110442_ok,t110443_ok,t110444_ok,t110445_ok,t110446_ok]
  decide +kernel
def t72448 : CertTree := (.branch false t110437 [(2,t110438),(4,t110439),(5,t110440),(8,t110441)])
theorem t72448_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,6,7,0,5,4] [] [] t72448 = true := by
  dsimp only [t72448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110437_ok,t110438_ok,t110439_ok,t110440_ok,t110441_ok]
  decide +kernel
def t72447 : CertTree := (.branch false t110432 [(2,t110433),(3,t110434),(4,t110435),(8,t110436)])
theorem t72447_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,6,8,0,5,4] [] [] t72447 = true := by
  dsimp only [t72447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110432_ok,t110433_ok,t110434_ok,t110435_ok,t110436_ok]
  decide +kernel
def t72446 : CertTree := (.branch false t110427 [(2,t110428),(3,t110429),(7,t110430),(8,t110431)])
theorem t72446_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,6,0,0,5,4] [] [] t72446 = true := by
  dsimp only [t72446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110427_ok,t110428_ok,t110429_ok,t110430_ok,t110431_ok]
  decide +kernel
def t72445 : CertTree := (.branch false t110422 [(2,t110423),(4,t110424),(7,t110425),(8,t110426)])
theorem t72445_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,0,0,5,4] [] [] t72445 = true := by
  dsimp only [t72445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110422_ok,t110423_ok,t110424_ok,t110425_ok,t110426_ok]
  decide +kernel
def t72444 : CertTree := (.branch false t110417 [(2,t110418),(3,t110419),(5,t110420),(7,t110421)])
theorem t72444_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,0,8,5,4] [] [] t72444 = true := by
  dsimp only [t72444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110417_ok,t110418_ok,t110419_ok,t110420_ok,t110421_ok]
  decide +kernel
def t72443 : CertTree := (.branch false t110412 [(2,t110413),(3,t110414),(5,t110415),(8,t110416)])
theorem t72443_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,8,0,5,4] [] [] t72443 = true := by
  dsimp only [t72443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110412_ok,t110413_ok,t110414_ok,t110415_ok,t110416_ok]
  decide +kernel
def t72442 : CertTree := (.branch false t110407 [(2,t110408),(3,t110409),(7,t110410),(8,t110411)])
theorem t72442_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,6,0,0,5,4] [] [] t72442 = true := by
  dsimp only [t72442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110407_ok,t110408_ok,t110409_ok,t110410_ok,t110411_ok]
  decide +kernel
def t72441 : CertTree := (.branch false t110402 [(2,t110403),(5,t110404),(7,t110405),(8,t110406)])
theorem t72441_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,6,0,0,5,4] [] [] t72441 = true := by
  dsimp only [t72441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110402_ok,t110403_ok,t110404_ok,t110405_ok,t110406_ok]
  decide +kernel
def t38955 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t38955_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,8,7,5,4] [] [] t38955 = true := by
  decide +kernel
def t38954 : CertTree := (.advance 9 11 t72453)
theorem t38954_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,6,0,7,5,4] [] [] t38954 = true := by
  dsimp only [t38954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72453_ok]
  decide +kernel
def t38953 : CertTree := (.advance 9 11 t72452)
theorem t38953_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,6,0,7,5,4] [] [] t38953 = true := by
  dsimp only [t38953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72452_ok]
  decide +kernel
def t38952 : CertTree := (.advance 9 11 t72451)
theorem t38952_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,6,0,7,5,4] [] [] t38952 = true := by
  dsimp only [t38952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72451_ok]
  decide +kernel
def t38951 : CertTree := (.conflictDup 1 3 9 11)
theorem t38951_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,6,0,7,5,4] [] [] t38951 = true := by
  decide +kernel
def t38950 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t38950_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,0,7,5,4] [8] [] t38950 = true := by
  decide +kernel
def t38949 : CertTree := (.conflictDup 6 8 8 10)
theorem t38949_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,7,8,5,4] [] [] t38949 = true := by
  decide +kernel
def t38948 : CertTree := (.advance 9 11 t72450)
theorem t38948_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,6,7,0,5,4] [] [] t38948 = true := by
  dsimp only [t38948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72450_ok]
  decide +kernel
def t38947 : CertTree := (.advance 9 11 t72449)
theorem t38947_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,6,7,0,5,4] [] [] t38947 = true := by
  dsimp only [t38947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72449_ok]
  decide +kernel
def t38946 : CertTree := (.advance 9 11 t72448)
theorem t38946_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,6,7,0,5,4] [] [] t38946 = true := by
  dsimp only [t38946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72448_ok]
  decide +kernel
def t38945 : CertTree := (.conflictDup 1 3 9 11)
theorem t38945_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,6,7,0,5,4] [] [] t38945 = true := by
  decide +kernel
def t38944 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t38944_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,7,0,5,4] [8] [] t38944 = true := by
  decide +kernel
def t38943 : CertTree := (.conflictDup 5 7 8 10)
theorem t38943_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,0,8,5,4] [] [] t38943 = true := by
  decide +kernel
def t38942 : CertTree := (.advance 9 11 t72447)
theorem t38942_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,8,0,5,4] [] [] t38942 = true := by
  dsimp only [t38942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72447_ok]
  decide +kernel
def t38941 : CertTree := (.advance 9 11 t72446)
theorem t38941_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,6,0,0,5,4] [] [] t38941 = true := by
  dsimp only [t38941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72446_ok]
  decide +kernel
def t38940 : CertTree := (.advance 9 11 t72445)
theorem t38940_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,6,0,0,5,4] [] [] t38940 = true := by
  dsimp only [t38940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72445_ok]
  decide +kernel
def t38939 : CertTree := (.conflictDup 1 3 9 11)
theorem t38939_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,6,0,0,5,4] [] [] t38939 = true := by
  decide +kernel
def t38938 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t38938_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,0,0,5,4] [8] [] t38938 = true := by
  decide +kernel
def t38937 : CertTree := (.advance 9 11 t72444)
theorem t38937_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,0,8,5,4] [] [] t38937 = true := by
  dsimp only [t38937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72444_ok]
  decide +kernel
def t38936 : CertTree := (.advance 9 11 t72443)
theorem t38936_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,8,0,5,4] [] [] t38936 = true := by
  dsimp only [t38936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72443_ok]
  decide +kernel
def t38935 : CertTree := (.advance 9 11 t72442)
theorem t38935_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,6,0,0,5,4] [] [] t38935 = true := by
  dsimp only [t38935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72442_ok]
  decide +kernel
def t38934 : CertTree := (.advance 9 11 t72441)
theorem t38934_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,6,0,0,5,4] [] [] t38934 = true := by
  dsimp only [t38934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72441_ok]
  decide +kernel
def t38933 : CertTree := (.conflictDup 1 3 9 11)
theorem t38933_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,6,0,0,5,4] [] [] t38933 = true := by
  decide +kernel
def t38932 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t38932_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,0,0,5,4] [8] [] t38932 = true := by
  decide +kernel
def t19617 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t19617_ok : checkTreeNode 12 85 8 [3,1,7,5,0,6,0,0,0,0,2] [] [] t19617 = true := by
  decide +kernel
def t19616 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19616_ok : checkTreeNode 12 85 8 [3,1,0,5,0,6,0,0,0,0,2] [7] [] t19616 = true := by
  decide +kernel
def t19322 : CertTree := (.branch false t38950 [(2,t38951),(3,t38952),(4,t38953),(5,t38954),(7,t38955)])
theorem t19322_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,0,7,5,4] [] [] t19322 = true := by
  dsimp only [t19322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38950_ok,t38951_ok,t38952_ok,t38953_ok,t38954_ok,t38955_ok]
  decide +kernel
def t19321 : CertTree := (.branch false t38944 [(2,t38945),(3,t38946),(4,t38947),(5,t38948),(8,t38949)])
theorem t19321_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,7,0,5,4] [] [] t19321 = true := by
  dsimp only [t19321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38944_ok,t38945_ok,t38946_ok,t38947_ok,t38948_ok,t38949_ok]
  decide +kernel
def t19320 : CertTree := (.branch false t38938 [(2,t38939),(3,t38940),(4,t38941),(7,t38942),(8,t38943)])
theorem t19320_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,6,0,0,5,4] [] [] t19320 = true := by
  dsimp only [t19320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38938_ok,t38939_ok,t38940_ok,t38941_ok,t38942_ok,t38943_ok]
  decide +kernel
def t19319 : CertTree := (.branch false t38932 [(2,t38933),(3,t38934),(5,t38935),(7,t38936),(8,t38937)])
theorem t19319_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,6,0,0,5,4] [] [] t19319 = true := by
  dsimp only [t19319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38932_ok,t38933_ok,t38934_ok,t38935_ok,t38936_ok,t38937_ok]
  decide +kernel
end Pure12L85
