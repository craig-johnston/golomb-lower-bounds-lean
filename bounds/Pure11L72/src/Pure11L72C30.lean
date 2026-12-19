import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229670 : CertTree := (.conflictDup 1 3 7 10)
theorem t229670_ok : checkTreeNode 11 72 17 [4,3,16,1,9,5,12,11,2,6] [] [] t229670 = true := by
  decide +kernel
def t229669 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229669_ok : checkTreeNode 11 72 17 [4,3,0,1,9,5,12,11,2,6] [16] [] t229669 = true := by
  decide +kernel
def t228180 : CertTree := (.branch false t229669 [(2,t229670)])
theorem t228180_ok : checkTreeNode 11 72 16 [4,3,0,1,9,5,12,11,2,6] [] [] t228180 = true := by
  dsimp only [t228180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229669_ok,t229670_ok]
  decide +kernel
def t225195 : CertTree := (.conflictDup 1 3 7 10)
theorem t225195_ok : checkTreeNode 11 72 15 [5,3,14,1,9,12,7,11,2,4] [] [] t225195 = true := by
  decide +kernel
def t225194 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225194_ok : checkTreeNode 11 72 15 [5,3,0,1,9,12,7,11,2,4] [14] [] t225194 = true := by
  decide +kernel
def t225193 : CertTree := (.conflictDup 2 5 6 10)
theorem t225193_ok : checkTreeNode 11 72 15 [4,3,14,1,9,12,5,11,2,6] [] [] t225193 = true := by
  decide +kernel
def t225192 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225192_ok : checkTreeNode 11 72 15 [4,3,0,1,9,12,5,11,2,6] [14] [] t225192 = true := by
  decide +kernel
def t225191 : CertTree := (.advance 3 6 t228180)
theorem t225191_ok : checkTreeNode 11 72 15 [4,3,0,1,9,5,12,11,2,6] [] [] t225191 = true := by
  dsimp only [t225191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228180_ok]
  decide +kernel
def t218833 : CertTree := (.branch false t225194 [(2,t225195)])
theorem t218833_ok : checkTreeNode 11 72 14 [5,3,0,1,9,12,7,11,2,4] [] [] t218833 = true := by
  dsimp only [t218833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225194_ok,t225195_ok]
  decide +kernel
def t218832 : CertTree := (.branch false t225192 [(2,t225193)])
theorem t218832_ok : checkTreeNode 11 72 14 [4,3,0,1,9,12,5,11,2,6] [] [] t218832 = true := by
  dsimp only [t218832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225192_ok,t225193_ok]
  decide +kernel
def t218831 : CertTree := (.advance 4 6 t225191)
theorem t218831_ok : checkTreeNode 11 72 14 [4,3,0,1,9,5,12,11,2,6] [] [] t218831 = true := by
  dsimp only [t218831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225191_ok]
  decide +kernel
def t204921 : CertTree := (.conflictDup 3 6 7 9)
theorem t204921_ok : checkTreeNode 11 72 13 [7,3,0,1,8,5,11,12,2,4] [] [] t204921 = true := by
  decide +kernel
def t204920 : CertTree := (.conflictDup 1 4 5 7)
theorem t204920_ok : checkTreeNode 11 72 13 [7,3,12,1,8,5,11,0,2,4] [] [] t204920 = true := by
  decide +kernel
def t204919 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204919_ok : checkTreeNode 11 72 13 [7,3,0,1,8,5,11,0,2,4] [12] [] t204919 = true := by
  decide +kernel
def t204918 : CertTree := (.conflictDup 3 5 7 10)
theorem t204918_ok : checkTreeNode 11 72 13 [5,3,0,1,12,11,10,7,2,4] [] [] t204918 = true := by
  decide +kernel
def t204917 : CertTree := (.conflictDup 2 4 7 10)
theorem t204917_ok : checkTreeNode 11 72 13 [5,3,12,1,0,11,10,7,2,4] [] [] t204917 = true := by
  decide +kernel
def t204916 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204916_ok : checkTreeNode 11 72 13 [5,3,0,1,0,11,10,7,2,4] [12] [] t204916 = true := by
  decide +kernel
def t204915 : CertTree := (.conflictDup 3 5 7 10)
theorem t204915_ok : checkTreeNode 11 72 13 [5,3,0,1,12,10,11,7,2,4] [] [] t204915 = true := by
  decide +kernel
def t204914 : CertTree := (.conflictDup 2 4 7 10)
theorem t204914_ok : checkTreeNode 11 72 13 [5,3,12,1,0,10,11,7,2,4] [] [] t204914 = true := by
  decide +kernel
def t204913 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204913_ok : checkTreeNode 11 72 13 [5,3,0,1,0,10,11,7,2,4] [12] [] t204913 = true := by
  decide +kernel
def t204912 : CertTree := (.conflictDup 4 6 6 10)
theorem t204912_ok : checkTreeNode 11 72 13 [5,3,0,1,12,10,7,9,2,4] [] [] t204912 = true := by
  decide +kernel
def t204911 : CertTree := (.conflictDup 1 3 7 10)
theorem t204911_ok : checkTreeNode 11 72 13 [5,3,12,1,0,10,7,9,2,4] [] [] t204911 = true := by
  decide +kernel
def t204910 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204910_ok : checkTreeNode 11 72 13 [5,3,0,1,0,10,7,9,2,4] [12] [] t204910 = true := by
  decide +kernel
def t204909 : CertTree := (.conflictDup 4 6 6 8)
theorem t204909_ok : checkTreeNode 11 72 13 [5,3,0,1,10,9,7,12,2,4] [] [] t204909 = true := by
  decide +kernel
def t204908 : CertTree := (.conflictDup 1 4 5 7)
theorem t204908_ok : checkTreeNode 11 72 13 [5,3,12,1,10,9,7,0,2,4] [] [] t204908 = true := by
  decide +kernel
def t204907 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204907_ok : checkTreeNode 11 72 13 [5,3,0,1,10,9,7,0,2,4] [12] [] t204907 = true := by
  decide +kernel
def t204906 : CertTree := (.advance 7 9 t218833)
theorem t204906_ok : checkTreeNode 11 72 13 [5,3,0,1,9,12,7,11,2,4] [] [] t204906 = true := by
  dsimp only [t204906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218833_ok]
  decide +kernel
def t204905 : CertTree := (.conflictDup 2 4 7 9)
theorem t204905_ok : checkTreeNode 11 72 13 [5,3,12,1,9,0,7,11,2,4] [] [] t204905 = true := by
  decide +kernel
def t204904 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204904_ok : checkTreeNode 11 72 13 [5,3,0,1,9,0,7,11,2,4] [12] [] t204904 = true := by
  decide +kernel
def t204903 : CertTree := (.conflictDup 5 7 7 10)
theorem t204903_ok : checkTreeNode 11 72 13 [5,3,0,1,9,11,7,12,2,4] [] [] t204903 = true := by
  decide +kernel
def t204902 : CertTree := (.conflictDup 0 3 4 6)
theorem t204902_ok : checkTreeNode 11 72 13 [5,3,12,1,9,11,7,0,2,4] [] [] t204902 = true := by
  decide +kernel
def t204901 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204901_ok : checkTreeNode 11 72 13 [5,3,0,1,9,11,7,0,2,4] [12] [] t204901 = true := by
  decide +kernel
def t204900 : CertTree := (.conflictDup 4 6 6 8)
theorem t204900_ok : checkTreeNode 11 72 13 [5,3,0,1,12,7,10,9,2,4] [] [] t204900 = true := by
  decide +kernel
def t204899 : CertTree := (.conflictDup 1 3 7 10)
theorem t204899_ok : checkTreeNode 11 72 13 [5,3,12,1,0,7,10,9,2,4] [] [] t204899 = true := by
  decide +kernel
def t204898 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204898_ok : checkTreeNode 11 72 13 [5,3,0,1,0,7,10,9,2,4] [12] [] t204898 = true := by
  decide +kernel
def t204897 : CertTree := (.conflictDup 3 6 7 10)
theorem t204897_ok : checkTreeNode 11 72 13 [5,3,0,1,10,7,9,12,2,4] [] [] t204897 = true := by
  decide +kernel
def t204896 : CertTree := (.conflictDup 1 4 5 7)
theorem t204896_ok : checkTreeNode 11 72 13 [5,3,12,1,10,7,9,0,2,4] [] [] t204896 = true := by
  decide +kernel
def t204895 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204895_ok : checkTreeNode 11 72 13 [5,3,0,1,10,7,9,0,2,4] [12] [] t204895 = true := by
  decide +kernel
def t204894 : CertTree := (.conflictDup 5 7 7 10)
theorem t204894_ok : checkTreeNode 11 72 13 [5,3,0,1,9,7,11,12,2,4] [] [] t204894 = true := by
  decide +kernel
def t204893 : CertTree := (.conflictDup 1 4 4 6)
theorem t204893_ok : checkTreeNode 11 72 13 [5,3,12,1,9,7,11,0,2,4] [] [] t204893 = true := by
  decide +kernel
def t204892 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204892_ok : checkTreeNode 11 72 13 [5,3,0,1,9,7,11,0,2,4] [12] [] t204892 = true := by
  decide +kernel
def t204891 : CertTree := (.conflictDup 3 6 7 10)
theorem t204891_ok : checkTreeNode 11 72 13 [4,3,0,1,10,9,5,12,2,6] [] [] t204891 = true := by
  decide +kernel
def t204890 : CertTree := (.conflictDup 0 3 4 6)
theorem t204890_ok : checkTreeNode 11 72 13 [4,3,12,1,10,9,5,0,2,6] [] [] t204890 = true := by
  decide +kernel
def t204889 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204889_ok : checkTreeNode 11 72 13 [4,3,0,1,10,9,5,0,2,6] [12] [] t204889 = true := by
  decide +kernel
def t204888 : CertTree := (.advance 7 9 t218832)
theorem t204888_ok : checkTreeNode 11 72 13 [4,3,0,1,9,12,5,11,2,6] [] [] t204888 = true := by
  dsimp only [t204888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218832_ok]
  decide +kernel
def t204887 : CertTree := (.conflictDup 0 3 7 10)
theorem t204887_ok : checkTreeNode 11 72 13 [4,3,12,1,9,0,5,11,2,6] [] [] t204887 = true := by
  decide +kernel
def t204886 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204886_ok : checkTreeNode 11 72 13 [4,3,0,1,9,0,5,11,2,6] [12] [] t204886 = true := by
  decide +kernel
def t204885 : CertTree := (.conflictDup 4 6 7 10)
theorem t204885_ok : checkTreeNode 11 72 13 [4,3,0,1,9,11,5,12,2,6] [] [] t204885 = true := by
  decide +kernel
def t204884 : CertTree := (.conflictDup 1 4 5 7)
theorem t204884_ok : checkTreeNode 11 72 13 [4,3,12,1,9,11,5,0,2,6] [] [] t204884 = true := by
  decide +kernel
def t204883 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204883_ok : checkTreeNode 11 72 13 [4,3,0,1,9,11,5,0,2,6] [12] [] t204883 = true := by
  decide +kernel
def t204882 : CertTree := (.conflictDup 4 6 7 10)
theorem t204882_ok : checkTreeNode 11 72 13 [4,3,0,1,12,5,10,9,2,6] [] [] t204882 = true := by
  decide +kernel
def t204881 : CertTree := (.conflictDup 0 3 6 8)
theorem t204881_ok : checkTreeNode 11 72 13 [4,3,12,1,0,5,10,9,2,6] [] [] t204881 = true := by
  decide +kernel
def t204880 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204880_ok : checkTreeNode 11 72 13 [4,3,0,1,0,5,10,9,2,6] [12] [] t204880 = true := by
  decide +kernel
def t204879 : CertTree := (.conflictDup 5 7 7 9)
theorem t204879_ok : checkTreeNode 11 72 13 [4,3,0,1,10,5,9,12,2,6] [] [] t204879 = true := by
  decide +kernel
def t204878 : CertTree := (.conflictDup 1 3 4 6)
theorem t204878_ok : checkTreeNode 11 72 13 [4,3,12,1,10,5,9,0,2,6] [] [] t204878 = true := by
  decide +kernel
def t204877 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204877_ok : checkTreeNode 11 72 13 [4,3,0,1,10,5,9,0,2,6] [12] [] t204877 = true := by
  decide +kernel
def t204876 : CertTree := (.advance 7 9 t218831)
theorem t204876_ok : checkTreeNode 11 72 13 [4,3,0,1,9,5,12,11,2,6] [] [] t204876 = true := by
  dsimp only [t204876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218831_ok]
  decide +kernel
def t204875 : CertTree := (.conflictDup 0 3 7 10)
theorem t204875_ok : checkTreeNode 11 72 13 [4,3,12,1,9,5,0,11,2,6] [] [] t204875 = true := by
  decide +kernel
def t204874 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204874_ok : checkTreeNode 11 72 13 [4,3,0,1,9,5,0,11,2,6] [12] [] t204874 = true := by
  decide +kernel
def t204873 : CertTree := (.conflictDup 4 6 7 9)
theorem t204873_ok : checkTreeNode 11 72 13 [4,3,0,1,9,5,11,12,2,6] [] [] t204873 = true := by
  decide +kernel
def t204872 : CertTree := (.conflictDup 1 4 5 7)
theorem t204872_ok : checkTreeNode 11 72 13 [4,3,12,1,9,5,11,0,2,6] [] [] t204872 = true := by
  decide +kernel
def t204871 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204871_ok : checkTreeNode 11 72 13 [4,3,0,1,9,5,11,0,2,6] [12] [] t204871 = true := by
  decide +kernel
def t179744 : CertTree := (.conflictDup 4 6 7 9)
theorem t179744_ok : checkTreeNode 11 72 12 [7,3,0,1,8,5,0,11,2,4] [] [] t179744 = true := by
  decide +kernel
def t179743 : CertTree := (.branch false t204919 [(2,t204920),(7,t204921)])
theorem t179743_ok : checkTreeNode 11 72 12 [7,3,0,1,8,5,11,0,2,4] [] [] t179743 = true := by
  dsimp only [t179743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204919_ok,t204920_ok,t204921_ok]
  decide +kernel
def t179742 : CertTree := (.conflictDup 1 3 3 6)
theorem t179742_ok : checkTreeNode 11 72 12 [7,3,11,1,8,5,0,0,2,4] [] [] t179742 = true := by
  decide +kernel
def t179741 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179741_ok : checkTreeNode 11 72 12 [7,3,0,1,8,5,0,0,2,4] [11] [] t179741 = true := by
  decide +kernel
def t179740 : CertTree := (.branch false t204916 [(2,t204917),(4,t204918)])
theorem t179740_ok : checkTreeNode 11 72 12 [5,3,0,1,0,11,10,7,2,4] [] [] t179740 = true := by
  dsimp only [t179740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204916_ok,t204917_ok,t204918_ok]
  decide +kernel
def t179739 : CertTree := (.dual 4 [(1,p 0x18c61220c4),(3,p 0x318c)] [])
theorem t179739_ok : checkTreeNode 11 72 12 [5,3,0,1,11,0,10,7,2,4] [] [] t179739 = true := by
  decide +kernel
def t179738 : CertTree := (.conflictDup 0 3 6 9)
theorem t179738_ok : checkTreeNode 11 72 12 [5,3,11,1,0,0,10,7,2,4] [] [] t179738 = true := by
  decide +kernel
def t179737 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t179737_ok : checkTreeNode 11 72 12 [5,3,0,1,0,0,10,7,2,4] [11] [] t179737 = true := by
  decide +kernel
def t179736 : CertTree := (.branch false t204913 [(2,t204914),(4,t204915)])
theorem t179736_ok : checkTreeNode 11 72 12 [5,3,0,1,0,10,11,7,2,4] [] [] t179736 = true := by
  dsimp only [t179736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204913_ok,t204914_ok,t204915_ok]
  decide +kernel
def t179735 : CertTree := (.dual 4 [(1,p 0x1ce71220c4),(3,p 0x39ce)] [])
theorem t179735_ok : checkTreeNode 11 72 12 [5,3,0,1,11,10,0,7,2,4] [] [] t179735 = true := by
  decide +kernel
def t179734 : CertTree := (.dual 4 [(1,p 0x111ce6162948),(1,p 0x1ce7162948)] [])
theorem t179734_ok : checkTreeNode 11 72 12 [5,3,11,1,0,10,0,7,2,4] [] [] t179734 = true := by
  decide +kernel
def t179733 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179733_ok : checkTreeNode 11 72 12 [5,3,0,1,0,10,0,7,2,4] [11] [] t179733 = true := by
  decide +kernel
def t179732 : CertTree := (.branch false t204910 [(2,t204911),(4,t204912)])
theorem t179732_ok : checkTreeNode 11 72 12 [5,3,0,1,0,10,7,9,2,4] [] [] t179732 = true := by
  dsimp only [t179732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204910_ok,t204911_ok,t204912_ok]
  decide +kernel
def t179731 : CertTree := (.branch false t204907 [(2,t204908),(7,t204909)])
theorem t179731_ok : checkTreeNode 11 72 12 [5,3,0,1,10,9,7,0,2,4] [] [] t179731 = true := by
  dsimp only [t179731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204907_ok,t204908_ok,t204909_ok]
  decide +kernel
def t179730 : CertTree := (.branch false t204904 [(2,t204905),(5,t204906)])
theorem t179730_ok : checkTreeNode 11 72 12 [5,3,0,1,9,0,7,11,2,4] [] [] t179730 = true := by
  dsimp only [t179730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204904_ok,t204905_ok,t204906_ok]
  decide +kernel
def t179729 : CertTree := (.branch false t204901 [(2,t204902),(7,t204903)])
theorem t179729_ok : checkTreeNode 11 72 12 [5,3,0,1,9,11,7,0,2,4] [] [] t179729 = true := by
  dsimp only [t179729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204901_ok,t204902_ok,t204903_ok]
  decide +kernel
def t179728 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t179728_ok : checkTreeNode 11 72 12 [5,3,11,1,9,0,7,0,2,4] [] [] t179728 = true := by
  decide +kernel
def t179727 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179727_ok : checkTreeNode 11 72 12 [5,3,0,1,9,0,7,0,2,4] [11] [] t179727 = true := by
  decide +kernel
def t179726 : CertTree := (.branch false t204898 [(2,t204899),(4,t204900)])
theorem t179726_ok : checkTreeNode 11 72 12 [5,3,0,1,0,7,10,9,2,4] [] [] t179726 = true := by
  dsimp only [t179726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204898_ok,t204899_ok,t204900_ok]
  decide +kernel
def t179725 : CertTree := (.branch false t204895 [(2,t204896),(7,t204897)])
theorem t179725_ok : checkTreeNode 11 72 12 [5,3,0,1,10,7,9,0,2,4] [] [] t179725 = true := by
  dsimp only [t179725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204895_ok,t204896_ok,t204897_ok]
  decide +kernel
def t179724 : CertTree := (.conflictDup 3 6 7 10)
theorem t179724_ok : checkTreeNode 11 72 12 [5,3,0,1,9,7,0,11,2,4] [] [] t179724 = true := by
  decide +kernel
def t179723 : CertTree := (.branch false t204892 [(2,t204893),(7,t204894)])
theorem t179723_ok : checkTreeNode 11 72 12 [5,3,0,1,9,7,11,0,2,4] [] [] t179723 = true := by
  dsimp only [t179723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204892_ok,t204893_ok,t204894_ok]
  decide +kernel
def t179722 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t179722_ok : checkTreeNode 11 72 12 [5,3,11,1,9,7,0,0,2,4] [] [] t179722 = true := by
  decide +kernel
def t179721 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179721_ok : checkTreeNode 11 72 12 [5,3,0,1,9,7,0,0,2,4] [11] [] t179721 = true := by
  decide +kernel
def t179720 : CertTree := (.conflictDup 5 7 7 10)
theorem t179720_ok : checkTreeNode 11 72 12 [6,3,0,1,0,4,11,8,2,5] [] [] t179720 = true := by
  decide +kernel
def t179719 : CertTree := (.conflictDup 4 6 7 10)
theorem t179719_ok : checkTreeNode 11 72 12 [6,3,0,1,11,4,0,8,2,5] [] [] t179719 = true := by
  decide +kernel
def t179718 : CertTree := (.conflictDup 1 4 7 10)
theorem t179718_ok : checkTreeNode 11 72 12 [6,3,11,1,0,4,0,8,2,5] [] [] t179718 = true := by
  decide +kernel
def t179717 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179717_ok : checkTreeNode 11 72 12 [6,3,0,1,0,4,0,8,2,5] [11] [] t179717 = true := by
  decide +kernel
def t179716 : CertTree := (.branch false t204889 [(2,t204890),(7,t204891)])
theorem t179716_ok : checkTreeNode 11 72 12 [4,3,0,1,10,9,5,0,2,6] [] [] t179716 = true := by
  dsimp only [t179716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204889_ok,t204890_ok,t204891_ok]
  decide +kernel
def t179715 : CertTree := (.branch false t204886 [(2,t204887),(5,t204888)])
theorem t179715_ok : checkTreeNode 11 72 12 [4,3,0,1,9,0,5,11,2,6] [] [] t179715 = true := by
  dsimp only [t179715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204886_ok,t204887_ok,t204888_ok]
  decide +kernel
def t179714 : CertTree := (.branch false t204883 [(2,t204884),(7,t204885)])
theorem t179714_ok : checkTreeNode 11 72 12 [4,3,0,1,9,11,5,0,2,6] [] [] t179714 = true := by
  dsimp only [t179714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204883_ok,t204884_ok,t204885_ok]
  decide +kernel
def t179713 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t179713_ok : checkTreeNode 11 72 12 [4,3,11,1,9,0,5,0,2,6] [] [] t179713 = true := by
  decide +kernel
def t179712 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179712_ok : checkTreeNode 11 72 12 [4,3,0,1,9,0,5,0,2,6] [11] [] t179712 = true := by
  decide +kernel
def t179711 : CertTree := (.branch false t204880 [(2,t204881),(4,t204882)])
theorem t179711_ok : checkTreeNode 11 72 12 [4,3,0,1,0,5,10,9,2,6] [] [] t179711 = true := by
  dsimp only [t179711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204880_ok,t204881_ok,t204882_ok]
  decide +kernel
def t179710 : CertTree := (.conflictDup 3 5 7 9)
theorem t179710_ok : checkTreeNode 11 72 12 [4,3,0,1,11,5,9,10,2,6] [] [] t179710 = true := by
  decide +kernel
def t179709 : CertTree := (.conflictDup 0 3 7 10)
theorem t179709_ok : checkTreeNode 11 72 12 [4,3,11,1,0,5,9,10,2,6] [] [] t179709 = true := by
  decide +kernel
def t179708 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179708_ok : checkTreeNode 11 72 12 [4,3,0,1,0,5,9,10,2,6] [11] [] t179708 = true := by
  decide +kernel
def t179707 : CertTree := (.branch false t204877 [(2,t204878),(7,t204879)])
theorem t179707_ok : checkTreeNode 11 72 12 [4,3,0,1,10,5,9,0,2,6] [] [] t179707 = true := by
  dsimp only [t179707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204877_ok,t204878_ok,t204879_ok]
  decide +kernel
def t179706 : CertTree := (.branch false t204874 [(2,t204875),(6,t204876)])
theorem t179706_ok : checkTreeNode 11 72 12 [4,3,0,1,9,5,0,11,2,6] [] [] t179706 = true := by
  dsimp only [t179706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204874_ok,t204875_ok,t204876_ok]
  decide +kernel
def t179705 : CertTree := (.branch false t204871 [(2,t204872),(7,t204873)])
theorem t179705_ok : checkTreeNode 11 72 12 [4,3,0,1,9,5,11,0,2,6] [] [] t179705 = true := by
  dsimp only [t179705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204871_ok,t204872_ok,t204873_ok]
  decide +kernel
def t179704 : CertTree := (.conflictDup 1 3 4 6)
theorem t179704_ok : checkTreeNode 11 72 12 [4,3,11,1,9,5,0,0,2,6] [] [] t179704 = true := by
  decide +kernel
def t179703 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179703_ok : checkTreeNode 11 72 12 [4,3,0,1,9,5,0,0,2,6] [11] [] t179703 = true := by
  decide +kernel
def t146007 : CertTree := (.branch false t179741 [(2,t179742),(6,t179743),(7,t179744)])
theorem t146007_ok : checkTreeNode 11 72 11 [7,3,0,1,8,5,0,0,2,4] [] [] t146007 = true := by
  dsimp only [t146007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179741_ok,t179742_ok,t179743_ok,t179744_ok]
  decide +kernel
def t146006 : CertTree := (.branch false t179737 [(2,t179738),(4,t179739),(5,t179740)])
theorem t146006_ok : checkTreeNode 11 72 11 [5,3,0,1,0,0,10,7,2,4] [] [] t146006 = true := by
  dsimp only [t146006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179737_ok,t179738_ok,t179739_ok,t179740_ok]
  decide +kernel
def t146005 : CertTree := (.branch false t179733 [(2,t179734),(4,t179735),(6,t179736)])
theorem t146005_ok : checkTreeNode 11 72 11 [5,3,0,1,0,10,0,7,2,4] [] [] t146005 = true := by
  dsimp only [t146005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179733_ok,t179734_ok,t179735_ok,t179736_ok]
  decide +kernel
def t146004 : CertTree := (.dual 4 [(1,p 0xf18c61220c4),(3,p 0x1e318c)] [])
theorem t146004_ok : checkTreeNode 11 72 11 [5,3,0,1,10,0,0,7,2,4] [] [] t146004 = true := by
  decide +kernel
def t146003 : CertTree := (.conflictDup 1 3 7 10)
theorem t146003_ok : checkTreeNode 11 72 11 [5,3,10,1,0,0,0,7,2,4] [] [] t146003 = true := by
  decide +kernel
def t146002 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t146002_ok : checkTreeNode 11 72 11 [5,3,0,1,0,0,0,7,2,4] [10] [] t146002 = true := by
  decide +kernel
def t146001 : CertTree := (.advance 7 9 t179732)
theorem t146001_ok : checkTreeNode 11 72 11 [5,3,0,1,0,10,7,9,2,4] [] [] t146001 = true := by
  dsimp only [t146001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179732_ok]
  decide +kernel
def t146000 : CertTree := (.conflictDup 3 5 7 9)
theorem t146000_ok : checkTreeNode 11 72 11 [5,3,0,1,10,0,7,9,2,4] [] [] t146000 = true := by
  decide +kernel
def t145999 : CertTree := (.conflictDup 2 4 7 9)
theorem t145999_ok : checkTreeNode 11 72 11 [5,3,10,1,0,0,7,9,2,4] [] [] t145999 = true := by
  decide +kernel
def t145998 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145998_ok : checkTreeNode 11 72 11 [5,3,0,1,0,0,7,9,2,4] [10] [] t145998 = true := by
  decide +kernel
def t145997 : CertTree := (.conflictDup 5 7 7 10)
theorem t145997_ok : checkTreeNode 11 72 11 [5,3,0,1,0,9,7,10,2,4] [] [] t145997 = true := by
  decide +kernel
def t145996 : CertTree := (.advance 3 5 t179731)
theorem t145996_ok : checkTreeNode 11 72 11 [5,3,0,1,10,9,7,0,2,4] [] [] t145996 = true := by
  dsimp only [t145996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179731_ok]
  decide +kernel
def t145995 : CertTree := (.dual 2 [(1,p 0x2508162948)] [])
theorem t145995_ok : checkTreeNode 11 72 11 [5,3,10,1,0,9,7,0,2,4] [] [] t145995 = true := by
  decide +kernel
def t145994 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145994_ok : checkTreeNode 11 72 11 [5,3,0,1,0,9,7,0,2,4] [10] [] t145994 = true := by
  decide +kernel
def t145993 : CertTree := (.branch false t179727 [(2,t179728),(5,t179729),(7,t179730)])
theorem t145993_ok : checkTreeNode 11 72 11 [5,3,0,1,9,0,7,0,2,4] [] [] t145993 = true := by
  dsimp only [t145993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179727_ok,t179728_ok,t179729_ok,t179730_ok]
  decide +kernel
def t145992 : CertTree := (.advance 7 9 t179726)
theorem t145992_ok : checkTreeNode 11 72 11 [5,3,0,1,0,7,10,9,2,4] [] [] t145992 = true := by
  dsimp only [t145992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179726_ok]
  decide +kernel
def t145991 : CertTree := (.conflictDup 3 5 7 9)
theorem t145991_ok : checkTreeNode 11 72 11 [5,3,0,1,10,7,0,9,2,4] [] [] t145991 = true := by
  decide +kernel
def t145990 : CertTree := (.conflictDup 2 4 7 9)
theorem t145990_ok : checkTreeNode 11 72 11 [5,3,10,1,0,7,0,9,2,4] [] [] t145990 = true := by
  decide +kernel
def t145989 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145989_ok : checkTreeNode 11 72 11 [5,3,0,1,0,7,0,9,2,4] [10] [] t145989 = true := by
  decide +kernel
def t145988 : CertTree := (.conflictDup 5 7 7 10)
theorem t145988_ok : checkTreeNode 11 72 11 [5,3,0,1,0,7,9,10,2,4] [] [] t145988 = true := by
  decide +kernel
def t145987 : CertTree := (.advance 3 5 t179725)
theorem t145987_ok : checkTreeNode 11 72 11 [5,3,0,1,10,7,9,0,2,4] [] [] t145987 = true := by
  dsimp only [t145987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179725_ok]
  decide +kernel
def t145986 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t145986_ok : checkTreeNode 11 72 11 [5,3,10,1,0,7,9,0,2,4] [] [] t145986 = true := by
  decide +kernel
def t145985 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145985_ok : checkTreeNode 11 72 11 [5,3,0,1,0,7,9,0,2,4] [10] [] t145985 = true := by
  decide +kernel
def t145984 : CertTree := (.branch false t179721 [(2,t179722),(6,t179723),(7,t179724)])
theorem t145984_ok : checkTreeNode 11 72 11 [5,3,0,1,9,7,0,0,2,4] [] [] t145984 = true := by
  dsimp only [t145984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179721_ok,t179722_ok,t179723_ok,t179724_ok]
  decide +kernel
def t145983 : CertTree := (.branch false t179717 [(2,t179718),(4,t179719),(6,t179720)])
theorem t145983_ok : checkTreeNode 11 72 11 [6,3,0,1,0,4,0,8,2,5] [] [] t145983 = true := by
  dsimp only [t145983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179717_ok,t179718_ok,t179719_ok,t179720_ok]
  decide +kernel
def t145982 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t145982_ok : checkTreeNode 11 72 11 [4,3,0,1,0,10,5,9,2,6] [] [] t145982 = true := by
  decide +kernel
def t145981 : CertTree := (.conflictDup 3 5 7 9)
theorem t145981_ok : checkTreeNode 11 72 11 [4,3,0,1,10,0,5,9,2,6] [] [] t145981 = true := by
  decide +kernel
def t145980 : CertTree := (.conflictDup 0 3 7 10)
theorem t145980_ok : checkTreeNode 11 72 11 [4,3,10,1,0,0,5,9,2,6] [] [] t145980 = true := by
  decide +kernel
def t145979 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145979_ok : checkTreeNode 11 72 11 [4,3,0,1,0,0,5,9,2,6] [10] [] t145979 = true := by
  decide +kernel
def t145978 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t145978_ok : checkTreeNode 11 72 11 [4,3,0,1,0,9,5,10,2,6] [] [] t145978 = true := by
  decide +kernel
def t145977 : CertTree := (.advance 3 5 t179716)
theorem t145977_ok : checkTreeNode 11 72 11 [4,3,0,1,10,9,5,0,2,6] [] [] t145977 = true := by
  dsimp only [t145977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179716_ok]
  decide +kernel
def t145976 : CertTree := (.conflictDup 1 4 5 7)
theorem t145976_ok : checkTreeNode 11 72 11 [4,3,10,1,0,9,5,0,2,6] [] [] t145976 = true := by
  decide +kernel
def t145975 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145975_ok : checkTreeNode 11 72 11 [4,3,0,1,0,9,5,0,2,6] [10] [] t145975 = true := by
  decide +kernel
def t145974 : CertTree := (.branch false t179712 [(2,t179713),(5,t179714),(7,t179715)])
theorem t145974_ok : checkTreeNode 11 72 11 [4,3,0,1,9,0,5,0,2,6] [] [] t145974 = true := by
  dsimp only [t145974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179712_ok,t179713_ok,t179714_ok,t179715_ok]
  decide +kernel
def t145973 : CertTree := (.advance 7 9 t179711)
theorem t145973_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,10,9,2,6] [] [] t145973 = true := by
  dsimp only [t145973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179711_ok]
  decide +kernel
def t145972 : CertTree := (.conflictDup 3 5 7 9)
theorem t145972_ok : checkTreeNode 11 72 11 [4,3,0,1,10,5,0,9,2,6] [] [] t145972 = true := by
  decide +kernel
def t145971 : CertTree := (.conflictDup 0 3 7 10)
theorem t145971_ok : checkTreeNode 11 72 11 [4,3,10,1,0,5,0,9,2,6] [] [] t145971 = true := by
  decide +kernel
def t145970 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145970_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,0,9,2,6] [10] [] t145970 = true := by
  decide +kernel
def t145969 : CertTree := (.branch false t179708 [(2,t179709),(4,t179710)])
theorem t145969_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,9,10,2,6] [] [] t145969 = true := by
  dsimp only [t145969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179708_ok,t179709_ok,t179710_ok]
  decide +kernel
def t145968 : CertTree := (.advance 3 5 t179707)
theorem t145968_ok : checkTreeNode 11 72 11 [4,3,0,1,10,5,9,0,2,6] [] [] t145968 = true := by
  dsimp only [t145968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179707_ok]
  decide +kernel
def t145967 : CertTree := (.conflictDup 1 4 5 7)
theorem t145967_ok : checkTreeNode 11 72 11 [4,3,10,1,0,5,9,0,2,6] [] [] t145967 = true := by
  decide +kernel
def t145966 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145966_ok : checkTreeNode 11 72 11 [4,3,0,1,0,5,9,0,2,6] [10] [] t145966 = true := by
  decide +kernel
def t145965 : CertTree := (.branch false t179703 [(2,t179704),(6,t179705),(7,t179706)])
theorem t145965_ok : checkTreeNode 11 72 11 [4,3,0,1,9,5,0,0,2,6] [] [] t145965 = true := by
  dsimp only [t145965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179703_ok,t179704_ok,t179705_ok,t179706_ok]
  decide +kernel
def t106875 : CertTree := (.advance 0 2 t146007)
theorem t106875_ok : checkTreeNode 11 72 10 [7,3,0,1,8,5,0,0,2,4] [] [] t106875 = true := by
  dsimp only [t106875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146007_ok]
  decide +kernel
def t106874 : CertTree := (.branch false t146002 [(2,t146003),(4,t146004),(5,t146005),(6,t146006)])
theorem t106874_ok : checkTreeNode 11 72 10 [5,3,0,1,0,0,0,7,2,4] [] [] t106874 = true := by
  dsimp only [t106874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146002_ok,t146003_ok,t146004_ok,t146005_ok,t146006_ok]
  decide +kernel
def t106873 : CertTree := (.branch false t145998 [(2,t145999),(4,t146000),(5,t146001)])
theorem t106873_ok : checkTreeNode 11 72 10 [5,3,0,1,0,0,7,9,2,4] [] [] t106873 = true := by
  dsimp only [t106873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145998_ok,t145999_ok,t146000_ok,t146001_ok]
  decide +kernel
def t106872 : CertTree := (.branch false t145994 [(2,t145995),(4,t145996),(7,t145997)])
theorem t106872_ok : checkTreeNode 11 72 10 [5,3,0,1,0,9,7,0,2,4] [] [] t106872 = true := by
  dsimp only [t106872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145994_ok,t145995_ok,t145996_ok,t145997_ok]
  decide +kernel
def t106871 : CertTree := (.advance 3 5 t145993)
theorem t106871_ok : checkTreeNode 11 72 10 [5,3,0,1,9,0,7,0,2,4] [] [] t106871 = true := by
  dsimp only [t106871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145993_ok]
  decide +kernel
def t106870 : CertTree := (.dual 5 [(1,p 0xa92838f3452902946),(1,p 0x1a294a),(1,p 0x318c)] [])
theorem t106870_ok : checkTreeNode 11 72 10 [5,3,9,1,0,0,7,0,2,4] [] [] t106870 = true := by
  decide +kernel
def t106869 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106869_ok : checkTreeNode 11 72 10 [5,3,0,1,0,0,7,0,2,4] [9] [] t106869 = true := by
  decide +kernel
def t106868 : CertTree := (.branch false t145989 [(2,t145990),(4,t145991),(6,t145992)])
theorem t106868_ok : checkTreeNode 11 72 10 [5,3,0,1,0,7,0,9,2,4] [] [] t106868 = true := by
  dsimp only [t106868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145989_ok,t145990_ok,t145991_ok,t145992_ok]
  decide +kernel
def t106867 : CertTree := (.branch false t145985 [(2,t145986),(4,t145987),(7,t145988)])
theorem t106867_ok : checkTreeNode 11 72 10 [5,3,0,1,0,7,9,0,2,4] [] [] t106867 = true := by
  dsimp only [t106867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145985_ok,t145986_ok,t145987_ok,t145988_ok]
  decide +kernel
def t106866 : CertTree := (.advance 3 5 t145984)
theorem t106866_ok : checkTreeNode 11 72 10 [5,3,0,1,9,7,0,0,2,4] [] [] t106866 = true := by
  dsimp only [t106866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145984_ok]
  decide +kernel
def t106865 : CertTree := (.dual 3 [(1,p 0xa9e39cc2c52902946)] [])
theorem t106865_ok : checkTreeNode 11 72 10 [5,3,9,1,0,7,0,0,2,4] [] [] t106865 = true := by
  decide +kernel
def t106864 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106864_ok : checkTreeNode 11 72 10 [5,3,0,1,0,7,0,0,2,4] [9] [] t106864 = true := by
  decide +kernel
def t106863 : CertTree := (.advance 7 9 t145983)
theorem t106863_ok : checkTreeNode 11 72 10 [6,3,0,1,0,4,0,8,2,5] [] [] t106863 = true := by
  dsimp only [t106863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145983_ok]
  decide +kernel
def t106862 : CertTree := (.branch false t145979 [(2,t145980),(4,t145981),(5,t145982)])
theorem t106862_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,5,9,2,6] [] [] t106862 = true := by
  dsimp only [t106862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145979_ok,t145980_ok,t145981_ok,t145982_ok]
  decide +kernel
def t106861 : CertTree := (.branch false t145975 [(2,t145976),(4,t145977),(7,t145978)])
theorem t106861_ok : checkTreeNode 11 72 10 [4,3,0,1,0,9,5,0,2,6] [] [] t106861 = true := by
  dsimp only [t106861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145975_ok,t145976_ok,t145977_ok,t145978_ok]
  decide +kernel
def t106860 : CertTree := (.advance 3 5 t145974)
theorem t106860_ok : checkTreeNode 11 72 10 [4,3,0,1,9,0,5,0,2,6] [] [] t106860 = true := by
  dsimp only [t106860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145974_ok]
  decide +kernel
def t106859 : CertTree := (.dual 10000 [(1111,p 0xa94838f3452902946),(1111,p 0x1321071e294a),(4445,p 0x1a294a)] [])
theorem t106859_ok : checkTreeNode 11 72 10 [4,3,9,1,0,0,5,0,2,6] [] [] t106859 = true := by
  decide +kernel
def t106858 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106858_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,5,0,2,6] [9] [] t106858 = true := by
  decide +kernel
def t106857 : CertTree := (.branch false t145970 [(2,t145971),(4,t145972),(6,t145973)])
theorem t106857_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,0,9,2,6] [] [] t106857 = true := by
  dsimp only [t106857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145970_ok,t145971_ok,t145972_ok,t145973_ok]
  decide +kernel
def t106856 : CertTree := (.branch false t145966 [(2,t145967),(4,t145968),(7,t145969)])
theorem t106856_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,9,0,2,6] [] [] t106856 = true := by
  dsimp only [t106856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145966_ok,t145967_ok,t145968_ok,t145969_ok]
  decide +kernel
def t106855 : CertTree := (.advance 3 5 t145965)
theorem t106855_ok : checkTreeNode 11 72 10 [4,3,0,1,9,5,0,0,2,6] [] [] t106855 = true := by
  dsimp only [t106855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145965_ok]
  decide +kernel
def t106854 : CertTree := (.dual 3 [(1,p 0xa9e39cc2c52902946)] [])
theorem t106854_ok : checkTreeNode 11 72 10 [4,3,9,1,0,5,0,0,2,6] [] [] t106854 = true := by
  decide +kernel
def t106853 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106853_ok : checkTreeNode 11 72 10 [4,3,0,1,0,5,0,0,2,6] [9] [] t106853 = true := by
  decide +kernel
def t67545 : CertTree := (.conflictDup 0 2 7 9)
theorem t67545_ok : checkTreeNode 11 72 9 [7,3,0,1,0,5,0,8,2,4] [] [] t67545 = true := by
  decide +kernel
def t67544 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t67544_ok : checkTreeNode 11 72 9 [7,3,0,1,0,5,8,0,2,4] [] [] t67544 = true := by
  decide +kernel
def t67543 : CertTree := (.advance 3 5 t106875)
theorem t67543_ok : checkTreeNode 11 72 9 [7,3,0,1,8,5,0,0,2,4] [] [] t67543 = true := by
  dsimp only [t67543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106875_ok]
  decide +kernel
def t67542 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t67542_ok : checkTreeNode 11 72 9 [7,3,8,1,0,5,0,0,2,4] [] [] t67542 = true := by
  decide +kernel
def t67541 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67541_ok : checkTreeNode 11 72 9 [7,3,0,1,0,5,0,0,2,4] [8] [] t67541 = true := by
  decide +kernel
def t67540 : CertTree := (.advance 7 9 t106874)
theorem t67540_ok : checkTreeNode 11 72 9 [5,3,0,1,0,0,0,7,2,4] [] [] t67540 = true := by
  dsimp only [t67540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106874_ok]
  decide +kernel
def t67539 : CertTree := (.branch false t106869 [(2,t106870),(4,t106871),(5,t106872),(7,t106873)])
theorem t67539_ok : checkTreeNode 11 72 9 [5,3,0,1,0,0,7,0,2,4] [] [] t67539 = true := by
  dsimp only [t67539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106869_ok,t106870_ok,t106871_ok,t106872_ok,t106873_ok]
  decide +kernel
def t67538 : CertTree := (.branch false t106864 [(2,t106865),(4,t106866),(6,t106867),(7,t106868)])
theorem t67538_ok : checkTreeNode 11 72 9 [5,3,0,1,0,7,0,0,2,4] [] [] t67538 = true := by
  dsimp only [t67538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106864_ok,t106865_ok,t106866_ok,t106867_ok,t106868_ok]
  decide +kernel
def t67537 : CertTree := (.advance 0 2 t106863)
theorem t67537_ok : checkTreeNode 11 72 9 [6,3,0,1,0,4,0,8,2,5] [] [] t67537 = true := by
  dsimp only [t67537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106863_ok]
  decide +kernel
def t67536 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t67536_ok : checkTreeNode 11 72 9 [6,3,0,1,0,4,8,0,2,5] [] [] t67536 = true := by
  decide +kernel
def t67535 : CertTree := (.conflictDup 0 2 3 5)
theorem t67535_ok : checkTreeNode 11 72 9 [6,3,0,1,8,4,0,0,2,5] [] [] t67535 = true := by
  decide +kernel
def t67534 : CertTree := (.conflictDup 0 2 2 4)
theorem t67534_ok : checkTreeNode 11 72 9 [6,3,8,1,0,4,0,0,2,5] [] [] t67534 = true := by
  decide +kernel
def t67533 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67533_ok : checkTreeNode 11 72 9 [6,3,0,1,0,4,0,0,2,5] [8] [] t67533 = true := by
  decide +kernel
def t67532 : CertTree := (.branch false t106858 [(2,t106859),(4,t106860),(5,t106861),(7,t106862)])
theorem t67532_ok : checkTreeNode 11 72 9 [4,3,0,1,0,0,5,0,2,6] [] [] t67532 = true := by
  dsimp only [t67532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106858_ok,t106859_ok,t106860_ok,t106861_ok,t106862_ok]
  decide +kernel
def t67531 : CertTree := (.branch false t106853 [(2,t106854),(4,t106855),(6,t106856),(7,t106857)])
theorem t67531_ok : checkTreeNode 11 72 9 [4,3,0,1,0,5,0,0,2,6] [] [] t67531 = true := by
  dsimp only [t67531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106853_ok,t106854_ok,t106855_ok,t106856_ok,t106857_ok]
  decide +kernel
def t36117 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105)] [])
theorem t36117_ok : checkTreeNode 11 72 8 [0,3,0,1,0,5,0,7,2,4] [] [] t36117 = true := by
  decide +kernel
def t36116 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t36116_ok : checkTreeNode 11 72 8 [0,3,0,1,0,5,7,0,2,4] [] [] t36116 = true := by
  decide +kernel
def t36115 : CertTree := (.dual 9999 [(769,p 0x55520e60e728739068c310b),(769,p 0x153c73983863105),(2308,p 0x88e7385)] [])
theorem t36115_ok : checkTreeNode 11 72 8 [0,3,0,1,7,5,0,0,2,4] [] [] t36115 = true := by
  decide +kernel
def t36114 : CertTree := (.dual 30 [(1,p 0x55528e622394818a30a510b),(2,p 0x2aa90730f18a40a5189),(2,p 0x153c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36114_ok : checkTreeNode 11 72 8 [0,3,7,1,0,5,0,0,2,4] [] [] t36114 = true := by
  decide +kernel
def t36113 : CertTree := (.branch false t67541 [(2,t67542),(4,t67543),(6,t67544),(7,t67545)])
theorem t36113_ok : checkTreeNode 11 72 8 [7,3,0,1,0,5,0,0,2,4] [] [] t36113 = true := by
  dsimp only [t36113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67541_ok,t67542_ok,t67543_ok,t67544_ok,t67545_ok]
  decide +kernel
def t36112 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36112_ok : checkTreeNode 11 72 8 [0,3,0,1,0,5,0,0,2,4] [7] [] t36112 = true := by
  decide +kernel
def t36111 : CertTree := (.advance 0 2 t67540)
theorem t36111_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,0,7,2,4] [] [] t36111 = true := by
  dsimp only [t36111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67540_ok]
  decide +kernel
def t36110 : CertTree := (.advance 0 2 t67539)
theorem t36110_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,7,0,2,4] [] [] t36110 = true := by
  dsimp only [t36110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67539_ok]
  decide +kernel
def t36109 : CertTree := (.advance 0 2 t67538)
theorem t36109_ok : checkTreeNode 11 72 8 [5,3,0,1,0,7,0,0,2,4] [] [] t36109 = true := by
  dsimp only [t36109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67538_ok]
  decide +kernel
def t36108 : CertTree := (.conflictDup 0 2 3 5)
theorem t36108_ok : checkTreeNode 11 72 8 [5,3,0,1,7,0,0,0,2,4] [] [] t36108 = true := by
  decide +kernel
def t36107 : CertTree := (.conflictDup 0 2 2 4)
theorem t36107_ok : checkTreeNode 11 72 8 [5,3,7,1,0,0,0,0,2,4] [] [] t36107 = true := by
  decide +kernel
def t36106 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t36106_ok : checkTreeNode 11 72 8 [5,3,0,1,0,0,0,0,2,4] [7] [] t36106 = true := by
  decide +kernel
def t36105 : CertTree := (.branch false t67533 [(2,t67534),(4,t67535),(6,t67536),(7,t67537)])
theorem t36105_ok : checkTreeNode 11 72 8 [6,3,0,1,0,4,0,0,2,5] [] [] t36105 = true := by
  dsimp only [t36105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67533_ok,t67534_ok,t67535_ok,t67536_ok,t67537_ok]
  decide +kernel
def t36104 : CertTree := (.advance 8 10 t67532)
theorem t36104_ok : checkTreeNode 11 72 8 [4,3,0,1,0,0,5,0,2,6] [] [] t36104 = true := by
  dsimp only [t36104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67532_ok]
  decide +kernel
def t36103 : CertTree := (.advance 8 10 t67531)
theorem t36103_ok : checkTreeNode 11 72 8 [4,3,0,1,0,5,0,0,2,6] [] [] t36103 = true := by
  dsimp only [t36103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67531_ok]
  decide +kernel
def t16656 : CertTree := (.branch false t36112 [(0,t36113),(2,t36114),(4,t36115),(6,t36116),(7,t36117)])
theorem t16656_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,0,0,2,4] [] [] t16656 = true := by
  dsimp only [t16656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36112_ok,t36113_ok,t36114_ok,t36115_ok,t36116_ok,t36117_ok]
  decide +kernel
def t16655 : CertTree := (.branch false t36106 [(2,t36107),(4,t36108),(5,t36109),(6,t36110),(7,t36111)])
theorem t16655_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,0,0,2,4] [] [] t16655 = true := by
  dsimp only [t16655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36106_ok,t36107_ok,t36108_ok,t36109_ok,t36110_ok,t36111_ok]
  decide +kernel
def t16654 : CertTree := (.dual 9999 [(937,p 0x2a51cc3c72906883109),(625,p 0x39ce3462904883105),(5001,p 0x3)] [])
theorem t16654_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,0,6,2,5] [] [] t16654 = true := by
  decide +kernel
def t16653 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t16653_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,6,0,2,5] [] [] t16653 = true := by
  decide +kernel
def t16652 : CertTree := (.conflictDup 3 5 8 10)
theorem t16652_ok : checkTreeNode 11 72 7 [0,3,0,1,6,4,0,0,2,5] [] [] t16652 = true := by
  decide +kernel
def t16651 : CertTree := (.conflictDup 2 4 8 10)
theorem t16651_ok : checkTreeNode 11 72 7 [0,3,6,1,0,4,0,0,2,5] [] [] t16651 = true := by
  decide +kernel
def t16650 : CertTree := (.advance 8 10 t36105)
theorem t16650_ok : checkTreeNode 11 72 7 [6,3,0,1,0,4,0,0,2,5] [] [] t16650 = true := by
  dsimp only [t16650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36105_ok]
  decide +kernel
def t16649 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16649_ok : checkTreeNode 11 72 7 [0,3,0,1,0,4,0,0,2,5] [6] [] t16649 = true := by
  decide +kernel
def t16648 : CertTree := (.conflictDup 0 2 8 10)
theorem t16648_ok : checkTreeNode 11 72 7 [5,3,0,1,0,4,0,0,2,6] [] [] t16648 = true := by
  decide +kernel
def t16647 : CertTree := (.conflictDup 0 2 7 9)
theorem t16647_ok : checkTreeNode 11 72 7 [5,3,0,1,0,4,0,6,2,0] [] [] t16647 = true := by
  decide +kernel
def t16646 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16646_ok : checkTreeNode 11 72 7 [5,3,0,1,0,4,6,0,2,0] [] [] t16646 = true := by
  decide +kernel
def t16645 : CertTree := (.dual 10 [(1,p 0x1529492aa92730739439c834518828c2),(1,p 0x1529492639ce)] [])
theorem t16645_ok : checkTreeNode 11 72 7 [5,3,0,1,6,4,0,0,2,0] [] [] t16645 = true := by
  decide +kernel
def t16644 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16644_ok : checkTreeNode 11 72 7 [5,3,6,1,0,4,0,0,2,0] [] [] t16644 = true := by
  decide +kernel
def t16643 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16643_ok : checkTreeNode 11 72 7 [5,3,0,1,0,4,0,0,2,0] [6] [] t16643 = true := by
  decide +kernel
def t16642 : CertTree := (.advance 0 2 t36104)
theorem t16642_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,5,0,2,6] [] [] t16642 = true := by
  dsimp only [t16642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36104_ok]
  decide +kernel
def t16641 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t16641_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,5,6,2,0] [] [] t16641 = true := by
  decide +kernel
def t16640 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16640_ok : checkTreeNode 11 72 7 [4,3,0,1,0,6,5,0,2,0] [] [] t16640 = true := by
  decide +kernel
def t16639 : CertTree := (.conflictDup 0 2 3 5)
theorem t16639_ok : checkTreeNode 11 72 7 [4,3,0,1,6,0,5,0,2,0] [] [] t16639 = true := by
  decide +kernel
def t16638 : CertTree := (.conflictDup 0 2 2 4)
theorem t16638_ok : checkTreeNode 11 72 7 [4,3,6,1,0,0,5,0,2,0] [] [] t16638 = true := by
  decide +kernel
def t16637 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t16637_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,5,0,2,0] [6] [] t16637 = true := by
  decide +kernel
def t16636 : CertTree := (.advance 0 2 t36103)
theorem t16636_ok : checkTreeNode 11 72 7 [4,3,0,1,0,5,0,0,2,6] [] [] t16636 = true := by
  dsimp only [t16636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36103_ok]
  decide +kernel
def t16635 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16635_ok : checkTreeNode 11 72 7 [4,3,0,1,0,5,0,6,2,0] [] [] t16635 = true := by
  decide +kernel
def t16634 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16634_ok : checkTreeNode 11 72 7 [4,3,0,1,0,5,6,0,2,0] [] [] t16634 = true := by
  decide +kernel
def t16633 : CertTree := (.conflictDup 0 2 3 5)
theorem t16633_ok : checkTreeNode 11 72 7 [4,3,0,1,6,5,0,0,2,0] [] [] t16633 = true := by
  decide +kernel
def t16632 : CertTree := (.conflictDup 0 2 2 4)
theorem t16632_ok : checkTreeNode 11 72 7 [4,3,6,1,0,5,0,0,2,0] [] [] t16632 = true := by
  decide +kernel
def t16631 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16631_ok : checkTreeNode 11 72 7 [4,3,0,1,0,5,0,0,2,0] [6] [] t16631 = true := by
  decide +kernel
def t5874 : CertTree := (.dual 10002 [(714,p 0x5513462904883109),(715,p 0x5513462904883105),(1428,p 0x3cd2c52903863105),(1429,p 0x68a5285)] [])
theorem t5874_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,0,5,2,4] [] [] t5874 = true := by
  decide +kernel
def t5873 : CertTree := (.dual 9999 [(667,p 0xa9483933c729058a3109),(666,p 0xa9483913c72905883109),(4667,p 0x3)] [])
theorem t5873_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,5,0,2,4] [] [] t5873 = true := by
  decide +kernel
def t5872 : CertTree := (.advance 8 10 t16656)
theorem t5872_ok : checkTreeNode 11 72 6 [0,3,0,1,0,5,0,0,2,4] [] [] t5872 = true := by
  dsimp only [t5872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16656_ok]
  decide +kernel
def t5871 : CertTree := (.conflictDup 3 5 8 10)
theorem t5871_ok : checkTreeNode 11 72 6 [0,3,0,1,5,0,0,0,2,4] [] [] t5871 = true := by
  decide +kernel
def t5870 : CertTree := (.conflictDup 2 4 8 10)
theorem t5870_ok : checkTreeNode 11 72 6 [0,3,5,1,0,0,0,0,2,4] [] [] t5870 = true := by
  decide +kernel
def t5869 : CertTree := (.advance 8 10 t16655)
theorem t5869_ok : checkTreeNode 11 72 6 [5,3,0,1,0,0,0,0,2,4] [] [] t5869 = true := by
  dsimp only [t5869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16655_ok]
  decide +kernel
def t5868 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t5868_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,0,0,2,4] [5] [] t5868 = true := by
  decide +kernel
def t5867 : CertTree := (.branch false t16649 [(0,t16650),(2,t16651),(4,t16652),(6,t16653),(7,t16654)])
theorem t5867_ok : checkTreeNode 11 72 6 [0,3,0,1,0,4,0,0,2,5] [] [] t5867 = true := by
  dsimp only [t5867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16649_ok,t16650_ok,t16651_ok,t16652_ok,t16653_ok,t16654_ok]
  decide +kernel
def t5866 : CertTree := (.dual 10002 [(541,p 0x2a529229482a51cc44729068c310b),(270,p 0x2a529229482a51cc3c729068a3109),(270,p 0x2a529229482641cc3462904883109),(2568,p 0xa94a485)] [])
theorem t5866_ok : checkTreeNode 11 72 6 [0,3,0,1,0,4,0,5,2,0] [] [] t5866 = true := by
  decide +kernel
def t5865 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c3c729058a3109),(666,p 0x2a529254a41c420c3c72905883109),(4667,p 0x14a503)] [])
theorem t5865_ok : checkTreeNode 11 72 6 [0,3,0,1,0,4,5,0,2,0] [] [] t5865 = true := by
  decide +kernel
def t5864 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728739068a310b),(2,p 0x1529492aa9073073945883109),(2,p 0xa94a4953c73983863107),(1,p 0x1529490e7385),(9,p 0x14a503)] [])
theorem t5864_ok : checkTreeNode 11 72 6 [0,3,0,1,5,4,0,0,2,0] [] [] t5864 = true := by
  decide +kernel
def t5863 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5863_ok : checkTreeNode 11 72 6 [0,3,5,1,0,4,0,0,2,0] [] [] t5863 = true := by
  decide +kernel
def t5862 : CertTree := (.branch false t16643 [(2,t16644),(4,t16645),(6,t16646),(7,t16647),(9,t16648)])
theorem t5862_ok : checkTreeNode 11 72 6 [5,3,0,1,0,4,0,0,2,0] [] [] t5862 = true := by
  dsimp only [t5862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16643_ok,t16644_ok,t16645_ok,t16646_ok,t16647_ok,t16648_ok]
  decide +kernel
def t5861 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5861_ok : checkTreeNode 11 72 6 [0,3,0,1,0,4,0,0,2,0] [5] [] t5861 = true := by
  decide +kernel
def t5860 : CertTree := (.conflictDup 0 2 8 10)
theorem t5860_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,0,2,5] [] [] t5860 = true := by
  decide +kernel
def t5859 : CertTree := (.conflictDup 0 2 7 9)
theorem t5859_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,5,2,0] [] [] t5859 = true := by
  decide +kernel
def t5858 : CertTree := (.branch false t16637 [(2,t16638),(4,t16639),(5,t16640),(7,t16641),(9,t16642)])
theorem t5858_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,5,0,2,0] [] [] t5858 = true := by
  dsimp only [t5858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16637_ok,t16638_ok,t16639_ok,t16640_ok,t16641_ok,t16642_ok]
  decide +kernel
def t5857 : CertTree := (.branch false t16631 [(2,t16632),(4,t16633),(6,t16634),(7,t16635),(9,t16636)])
theorem t5857_ok : checkTreeNode 11 72 6 [4,3,0,1,0,5,0,0,2,0] [] [] t5857 = true := by
  dsimp only [t5857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16631_ok,t16632_ok,t16633_ok,t16634_ok,t16635_ok,t16636_ok]
  decide +kernel
def t5856 : CertTree := (.dual 10001 [(154,p 0x2a52925554c7314398834618828c2),(769,p 0x2a52925554c731439882c518828c2),(154,p 0x2a529255544731439882c518828c2),(461,p 0x54a52499e318c),(308,p 0xa94a489420318c),(462,p 0x54a524318c),(3230,p 0x5294)] [])
theorem t5856_ok : checkTreeNode 11 72 6 [4,3,0,1,5,0,0,0,2,0] [] [] t5856 = true := by
  decide +kernel
def t5855 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t5855_ok : checkTreeNode 11 72 6 [4,3,5,1,0,0,0,0,2,0] [] [] t5855 = true := by
  decide +kernel
def t5854 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t5854_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,0,2,0] [5] [] t5854 = true := by
  decide +kernel
def t1609 : CertTree := (.branch false t5868 [(0,t5869),(2,t5870),(4,t5871),(5,t5872),(6,t5873),(7,t5874)])
theorem t1609_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,0,2,4] [] [] t1609 = true := by
  dsimp only [t1609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5868_ok,t5869_ok,t5870_ok,t5871_ok,t5872_ok,t5873_ok,t5874_ok]
  decide +kernel
def t1608 : CertTree := (.dual 10002 [(1667,p 0x54a52452904d13462904883109),(833,p 0xa94a48a52089a58a5205),(833,p 0x1529491a58a5205)] [])
theorem t1608_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,4,2,0] [] [] t1608 = true := by
  decide +kernel
def t1607 : CertTree := (.dual 8 [(1,p 0x54a524a9483933c729058a3109),(2,p 0xa94a485)] [])
theorem t1607_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,4,0,2,0] [] [] t1607 = true := by
  decide +kernel
def t1606 : CertTree := (.branch false t5861 [(0,t5862),(2,t5863),(4,t5864),(6,t5865),(7,t5866),(9,t5867)])
theorem t1606_ok : checkTreeNode 11 72 5 [0,3,0,1,0,4,0,0,2,0] [] [] t1606 = true := by
  dsimp only [t1606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5861_ok,t5862_ok,t5863_ok,t5864_ok,t5865_ok,t5866_ok,t5867_ok]
  decide +kernel
def t1605 : CertTree := (.dual 9999 [(135,p 0x54a524aaaa92628931068c310b),(946,p 0x54a524aaa78e628731058a310b),(1284,p 0x1529492678c6305),(203,p 0x54a52478c6305),(810,p 0x1529490c6305)] [])
theorem t1605_ok : checkTreeNode 11 72 5 [0,3,0,1,4,0,0,0,2,0] [] [] t1605 = true := by
  decide +kernel
def t1604 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394818a30a510b),(2,p 0x2a529255544f18a40a5189),(2,p 0x1529492a79e68a5207),(1,p 0x1529491e68a5285),(9,p 0x14a503)] [])
theorem t1604_ok : checkTreeNode 11 72 5 [0,3,4,1,0,0,0,0,2,0] [] [] t1604 = true := by
  decide +kernel
def t1603 : CertTree := (.branch false t5854 [(2,t5855),(4,t5856),(5,t5857),(6,t5858),(7,t5859),(9,t5860)])
theorem t1603_ok : checkTreeNode 11 72 5 [4,3,0,1,0,0,0,0,2,0] [] [] t1603 = true := by
  dsimp only [t1603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5854_ok,t5855_ok,t5856_ok,t5857_ok,t5858_ok,t5859_ok,t5860_ok]
  decide +kernel
def t1602 : CertTree := (.dual 30 [(1,p 0xa94a49555544729068a310b),(2,p 0xa94a4955513c62905883109),(2,p 0xa94a4953cf3452903863107),(1,p 0x1529491e68a5285),(9,p 0x14a503)] [])
theorem t1602_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,0,2,0] [4] [] t1602 = true := by
  decide +kernel
def t306 : CertTree := (.dual 50 [(2,p 0xa94a49555524c512620d34b),(1,p 0xa94a4955511cc50e620d2cb),(2,p 0xa94a49554f1cc50e620b2cb),(3,p 0x54a5244210143),(2,p 0xa5284210143),(3,p 0x5294143),(17,p 0x14a503)] [])
theorem t306_ok : checkTreeNode 11 72 4 [0,0,0,1,3,0,0,0,2,0] [] [] t306 = true := by
  decide +kernel
def t305 : CertTree := (.dual 10003 [(53,p 0xa94a4955533c7290394634d),(263,p 0xa94a4955513c62903146249),(947,p 0xa94a4955513c62902946249),(53,p 0xa94a4954d13c62902946249),(263,p 0xa94a4953cf3462902946249),(158,p 0x54a52479a294a145),(316,p 0x294a0c6303),(2947,p 0x14a503)] [])
theorem t305_ok : checkTreeNode 11 72 4 [0,0,3,1,0,0,0,0,2,0] [] [] t305 = true := by
  decide +kernel
def t304 : CertTree := (.branch false t1602 [(0,t1603),(2,t1604),(4,t1605),(5,t1606),(6,t1607),(7,t1608),(9,t1609)])
theorem t304_ok : checkTreeNode 11 72 4 [0,3,0,1,0,0,0,0,2,0] [] [] t304 = true := by
  dsimp only [t304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1602_ok,t1603_ok,t1604_ok,t1605_ok,t1606_ok,t1607_ok,t1608_ok,t1609_ok]
  decide +kernel
end Pure11L72
