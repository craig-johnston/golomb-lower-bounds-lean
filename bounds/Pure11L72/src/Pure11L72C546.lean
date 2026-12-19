import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t170204 : CertTree := (.conflictDup 4 6 8 10)
theorem t170204_ok : checkTreeNode 11 72 12 [2,1,0,8,7,10,4,5,11,6] [] [] t170204 = true := by
  decide +kernel
def t170203 : CertTree := (.conflictDup 2 4 5 8)
theorem t170203_ok : checkTreeNode 11 72 12 [2,1,11,8,7,10,4,5,0,6] [] [] t170203 = true := by
  decide +kernel
def t170202 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170202_ok : checkTreeNode 11 72 12 [2,1,0,8,7,10,4,5,0,6] [11] [] t170202 = true := by
  decide +kernel
def t170201 : CertTree := (.conflictDup 4 7 7 10)
theorem t170201_ok : checkTreeNode 11 72 12 [2,1,0,7,8,10,4,5,11,6] [] [] t170201 = true := by
  decide +kernel
def t170200 : CertTree := (.conflictDup 1 4 5 8)
theorem t170200_ok : checkTreeNode 11 72 12 [2,1,11,7,8,10,4,5,0,6] [] [] t170200 = true := by
  decide +kernel
def t170199 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170199_ok : checkTreeNode 11 72 12 [2,1,0,7,8,10,4,5,0,6] [11] [] t170199 = true := by
  decide +kernel
def t170198 : CertTree := (.conflictDup 5 7 8 10)
theorem t170198_ok : checkTreeNode 11 72 12 [2,1,0,10,6,11,4,5,8,7] [] [] t170198 = true := by
  decide +kernel
def t170197 : CertTree := (.conflictDup 0 4 6 10)
theorem t170197_ok : checkTreeNode 11 72 12 [2,1,11,10,6,0,4,5,8,7] [] [] t170197 = true := by
  decide +kernel
def t170196 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170196_ok : checkTreeNode 11 72 12 [2,1,0,10,6,0,4,5,8,7] [11] [] t170196 = true := by
  decide +kernel
def t170195 : CertTree := (.conflictDup 5 7 8 10)
theorem t170195_ok : checkTreeNode 11 72 12 [2,1,0,6,10,11,4,5,8,7] [] [] t170195 = true := by
  decide +kernel
def t170194 : CertTree := (.conflictDup 0 4 7 10)
theorem t170194_ok : checkTreeNode 11 72 12 [2,1,11,6,10,0,4,5,8,7] [] [] t170194 = true := by
  decide +kernel
def t170193 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170193_ok : checkTreeNode 11 72 12 [2,1,0,6,10,0,4,5,8,7] [11] [] t170193 = true := by
  decide +kernel
def t133927 : CertTree := (.conflictDup 4 6 7 10)
theorem t133927_ok : checkTreeNode 11 72 11 [2,1,0,0,8,10,4,5,7,6] [] [] t133927 = true := by
  decide +kernel
def t133926 : CertTree := (.conflictDup 3 5 7 10)
theorem t133926_ok : checkTreeNode 11 72 11 [2,1,0,10,8,0,4,5,7,6] [] [] t133926 = true := by
  decide +kernel
def t133925 : CertTree := (.conflictDup 0 3 8 10)
theorem t133925_ok : checkTreeNode 11 72 11 [2,1,10,0,8,0,4,5,7,6] [] [] t133925 = true := by
  decide +kernel
def t133924 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133924_ok : checkTreeNode 11 72 11 [2,1,0,0,8,0,4,5,7,6] [10] [] t133924 = true := by
  decide +kernel
def t133923 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t133923_ok : checkTreeNode 11 72 11 [2,1,0,8,0,10,4,5,7,6] [] [] t133923 = true := by
  decide +kernel
def t133922 : CertTree := (.conflictDup 3 5 7 10)
theorem t133922_ok : checkTreeNode 11 72 11 [2,1,0,8,10,0,4,5,7,6] [] [] t133922 = true := by
  decide +kernel
def t133921 : CertTree := (.conflictDup 0 3 8 10)
theorem t133921_ok : checkTreeNode 11 72 11 [2,1,10,8,0,0,4,5,7,6] [] [] t133921 = true := by
  decide +kernel
def t133920 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133920_ok : checkTreeNode 11 72 11 [2,1,0,8,0,0,4,5,7,6] [10] [] t133920 = true := by
  decide +kernel
def t133919 : CertTree := (.conflictDup 5 8 8 10)
theorem t133919_ok : checkTreeNode 11 72 11 [2,1,0,0,8,7,4,5,10,6] [] [] t133919 = true := by
  decide +kernel
def t133918 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t133918_ok : checkTreeNode 11 72 11 [2,1,0,10,8,7,4,5,0,6] [] [] t133918 = true := by
  decide +kernel
def t133917 : CertTree := (.conflictDup 1 3 5 7)
theorem t133917_ok : checkTreeNode 11 72 11 [2,1,10,0,8,7,4,5,0,6] [] [] t133917 = true := by
  decide +kernel
def t133916 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t133916_ok : checkTreeNode 11 72 11 [2,1,0,0,8,7,4,5,0,6] [10] [] t133916 = true := by
  decide +kernel
def t133915 : CertTree := (.conflictDup 5 8 8 10)
theorem t133915_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,4,5,10,6] [] [] t133915 = true := by
  decide +kernel
def t133914 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t133914_ok : checkTreeNode 11 72 11 [2,1,0,8,10,7,4,5,0,6] [] [] t133914 = true := by
  decide +kernel
def t133913 : CertTree := (.conflictDup 1 3 5 7)
theorem t133913_ok : checkTreeNode 11 72 11 [2,1,10,8,0,7,4,5,0,6] [] [] t133913 = true := by
  decide +kernel
def t133912 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t133912_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,4,5,0,6] [10] [] t133912 = true := by
  decide +kernel
def t133911 : CertTree := (.conflictDup 5 7 8 10)
theorem t133911_ok : checkTreeNode 11 72 11 [2,1,0,0,7,10,4,5,8,6] [] [] t133911 = true := by
  decide +kernel
def t133910 : CertTree := (.conflictDup 3 5 6 9)
theorem t133910_ok : checkTreeNode 11 72 11 [2,1,0,10,7,0,4,5,8,6] [] [] t133910 = true := by
  decide +kernel
def t133909 : CertTree := (.conflictDup 0 3 7 9)
theorem t133909_ok : checkTreeNode 11 72 11 [2,1,10,0,7,0,4,5,8,6] [] [] t133909 = true := by
  decide +kernel
def t133908 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133908_ok : checkTreeNode 11 72 11 [2,1,0,0,7,0,4,5,8,6] [10] [] t133908 = true := by
  decide +kernel
def t133907 : CertTree := (.conflictDup 4 6 7 9)
theorem t133907_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,4,5,10,6] [] [] t133907 = true := by
  decide +kernel
def t133906 : CertTree := (.conflictDup 3 5 5 8)
theorem t133906_ok : checkTreeNode 11 72 11 [2,1,0,10,7,8,4,5,0,6] [] [] t133906 = true := by
  decide +kernel
def t133905 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t133905_ok : checkTreeNode 11 72 11 [2,1,10,0,7,8,4,5,0,6] [] [] t133905 = true := by
  decide +kernel
def t133904 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t133904_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,4,5,0,6] [10] [] t133904 = true := by
  decide +kernel
def t133903 : CertTree := (.conflictDup 3 5 7 9)
theorem t133903_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,4,5,10,6] [] [] t133903 = true := by
  decide +kernel
def t133902 : CertTree := (.branch false t170202 [(2,t170203),(8,t170204)])
theorem t133902_ok : checkTreeNode 11 72 11 [2,1,0,8,7,10,4,5,0,6] [] [] t133902 = true := by
  dsimp only [t133902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170202_ok,t170203_ok,t170204_ok]
  decide +kernel
def t133901 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t133901_ok : checkTreeNode 11 72 11 [2,1,10,8,7,0,4,5,0,6] [] [] t133901 = true := by
  decide +kernel
def t133900 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t133900_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,4,5,0,6] [10] [] t133900 = true := by
  decide +kernel
def t133899 : CertTree := (.conflictDup 5 7 8 10)
theorem t133899_ok : checkTreeNode 11 72 11 [2,1,0,7,0,10,4,5,8,6] [] [] t133899 = true := by
  decide +kernel
def t133898 : CertTree := (.conflictDup 3 5 6 9)
theorem t133898_ok : checkTreeNode 11 72 11 [2,1,0,7,10,0,4,5,8,6] [] [] t133898 = true := by
  decide +kernel
def t133897 : CertTree := (.conflictDup 0 3 7 9)
theorem t133897_ok : checkTreeNode 11 72 11 [2,1,10,7,0,0,4,5,8,6] [] [] t133897 = true := by
  decide +kernel
def t133896 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133896_ok : checkTreeNode 11 72 11 [2,1,0,7,0,0,4,5,8,6] [10] [] t133896 = true := by
  decide +kernel
def t133895 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t133895_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,4,5,10,6] [] [] t133895 = true := by
  decide +kernel
def t133894 : CertTree := (.conflictDup 3 5 5 8)
theorem t133894_ok : checkTreeNode 11 72 11 [2,1,0,7,10,8,4,5,0,6] [] [] t133894 = true := by
  decide +kernel
def t133893 : CertTree := (.conflictDup 2 4 5 8)
theorem t133893_ok : checkTreeNode 11 72 11 [2,1,10,7,0,8,4,5,0,6] [] [] t133893 = true := by
  decide +kernel
def t133892 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t133892_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,4,5,0,6] [10] [] t133892 = true := by
  decide +kernel
def t133891 : CertTree := (.conflictDup 3 5 7 9)
theorem t133891_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,4,5,10,6] [] [] t133891 = true := by
  decide +kernel
def t133890 : CertTree := (.branch false t170199 [(2,t170200),(8,t170201)])
theorem t133890_ok : checkTreeNode 11 72 11 [2,1,0,7,8,10,4,5,0,6] [] [] t133890 = true := by
  dsimp only [t133890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170199_ok,t170200_ok,t170201_ok]
  decide +kernel
def t133889 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t133889_ok : checkTreeNode 11 72 11 [2,1,10,7,8,0,4,5,0,6] [] [] t133889 = true := by
  decide +kernel
def t133888 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t133888_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,4,5,0,6] [10] [] t133888 = true := by
  decide +kernel
def t133887 : CertTree := (.conflictDup 4 7 7 10)
theorem t133887_ok : checkTreeNode 11 72 11 [2,1,0,0,6,10,4,5,8,7] [] [] t133887 = true := by
  decide +kernel
def t133886 : CertTree := (.branch false t170196 [(2,t170197),(5,t170198)])
theorem t133886_ok : checkTreeNode 11 72 11 [2,1,0,10,6,0,4,5,8,7] [] [] t133886 = true := by
  dsimp only [t133886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170196_ok,t170197_ok,t170198_ok]
  decide +kernel
def t133885 : CertTree := (.conflictDup 0 3 7 9)
theorem t133885_ok : checkTreeNode 11 72 11 [2,1,10,0,6,0,4,5,8,7] [] [] t133885 = true := by
  decide +kernel
def t133884 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133884_ok : checkTreeNode 11 72 11 [2,1,0,0,6,0,4,5,8,7] [10] [] t133884 = true := by
  decide +kernel
def t133883 : CertTree := (.conflictDup 4 7 7 10)
theorem t133883_ok : checkTreeNode 11 72 11 [2,1,0,0,6,10,4,5,7,8] [] [] t133883 = true := by
  decide +kernel
def t133882 : CertTree := (.conflictDup 3 5 6 9)
theorem t133882_ok : checkTreeNode 11 72 11 [2,1,0,10,6,0,4,5,7,8] [] [] t133882 = true := by
  decide +kernel
def t133881 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t133881_ok : checkTreeNode 11 72 11 [2,1,10,0,6,0,4,5,7,8] [] [] t133881 = true := by
  decide +kernel
def t133880 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133880_ok : checkTreeNode 11 72 11 [2,1,0,0,6,0,4,5,7,8] [10] [] t133880 = true := by
  decide +kernel
def t133879 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t133879_ok : checkTreeNode 11 72 11 [2,1,0,6,0,10,4,5,8,7] [] [] t133879 = true := by
  decide +kernel
def t133878 : CertTree := (.branch false t170193 [(2,t170194),(5,t170195)])
theorem t133878_ok : checkTreeNode 11 72 11 [2,1,0,6,10,0,4,5,8,7] [] [] t133878 = true := by
  dsimp only [t133878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170193_ok,t170194_ok,t170195_ok]
  decide +kernel
def t133877 : CertTree := (.conflictDup 0 3 7 9)
theorem t133877_ok : checkTreeNode 11 72 11 [2,1,10,6,0,0,4,5,8,7] [] [] t133877 = true := by
  decide +kernel
def t133876 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133876_ok : checkTreeNode 11 72 11 [2,1,0,6,0,0,4,5,8,7] [10] [] t133876 = true := by
  decide +kernel
def t94544 : CertTree := (.branch false t133924 [(2,t133925),(3,t133926),(5,t133927)])
theorem t94544_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,4,5,7,6] [] [] t94544 = true := by
  dsimp only [t94544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133924_ok,t133925_ok,t133926_ok,t133927_ok]
  decide +kernel
def t94543 : CertTree := (.branch false t133920 [(2,t133921),(4,t133922),(5,t133923)])
theorem t94543_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,4,5,7,6] [] [] t94543 = true := by
  dsimp only [t94543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133920_ok,t133921_ok,t133922_ok,t133923_ok]
  decide +kernel
def t94542 : CertTree := (.branch false t133916 [(2,t133917),(3,t133918),(8,t133919)])
theorem t94542_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,4,5,0,6] [] [] t94542 = true := by
  dsimp only [t94542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133916_ok,t133917_ok,t133918_ok,t133919_ok]
  decide +kernel
def t94541 : CertTree := (.branch false t133912 [(2,t133913),(4,t133914),(8,t133915)])
theorem t94541_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,4,5,0,6] [] [] t94541 = true := by
  dsimp only [t94541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133912_ok,t133913_ok,t133914_ok,t133915_ok]
  decide +kernel
def t94540 : CertTree := (.branch false t133908 [(2,t133909),(3,t133910),(5,t133911)])
theorem t94540_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,4,5,8,6] [] [] t94540 = true := by
  dsimp only [t94540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133908_ok,t133909_ok,t133910_ok,t133911_ok]
  decide +kernel
def t94539 : CertTree := (.branch false t133904 [(2,t133905),(3,t133906),(8,t133907)])
theorem t94539_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,4,5,0,6] [] [] t94539 = true := by
  dsimp only [t94539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133904_ok,t133905_ok,t133906_ok,t133907_ok]
  decide +kernel
def t94538 : CertTree := (.branch false t133900 [(2,t133901),(5,t133902),(8,t133903)])
theorem t94538_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,4,5,0,6] [] [] t94538 = true := by
  dsimp only [t94538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133900_ok,t133901_ok,t133902_ok,t133903_ok]
  decide +kernel
def t94537 : CertTree := (.branch false t133896 [(2,t133897),(4,t133898),(5,t133899)])
theorem t94537_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,4,5,8,6] [] [] t94537 = true := by
  dsimp only [t94537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133896_ok,t133897_ok,t133898_ok,t133899_ok]
  decide +kernel
def t94536 : CertTree := (.branch false t133892 [(2,t133893),(4,t133894),(8,t133895)])
theorem t94536_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,4,5,0,6] [] [] t94536 = true := by
  dsimp only [t94536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133892_ok,t133893_ok,t133894_ok,t133895_ok]
  decide +kernel
def t94535 : CertTree := (.branch false t133888 [(2,t133889),(5,t133890),(8,t133891)])
theorem t94535_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,4,5,0,6] [] [] t94535 = true := by
  dsimp only [t94535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133888_ok,t133889_ok,t133890_ok,t133891_ok]
  decide +kernel
def t94534 : CertTree := (.branch false t133884 [(2,t133885),(3,t133886),(5,t133887)])
theorem t94534_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,4,5,8,7] [] [] t94534 = true := by
  dsimp only [t94534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133884_ok,t133885_ok,t133886_ok,t133887_ok]
  decide +kernel
def t94533 : CertTree := (.branch false t133880 [(2,t133881),(3,t133882),(5,t133883)])
theorem t94533_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,4,5,7,8] [] [] t94533 = true := by
  dsimp only [t94533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133880_ok,t133881_ok,t133882_ok,t133883_ok]
  decide +kernel
def t94532 : CertTree := (.branch false t133876 [(2,t133877),(4,t133878),(5,t133879)])
theorem t94532_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,4,5,8,7] [] [] t94532 = true := by
  dsimp only [t94532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133876_ok,t133877_ok,t133878_ok,t133879_ok]
  decide +kernel
def t57553 : CertTree := (.conflictDup 5 7 7 9)
theorem t57553_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,4,5,7,6] [] [] t57553 = true := by
  decide +kernel
def t57552 : CertTree := (.advance 6 8 t94544)
theorem t57552_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,4,5,7,6] [] [] t57552 = true := by
  dsimp only [t57552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94544_ok]
  decide +kernel
def t57551 : CertTree := (.advance 6 8 t94543)
theorem t57551_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,4,5,7,6] [] [] t57551 = true := by
  dsimp only [t57551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94543_ok]
  decide +kernel
def t57550 : CertTree := (.conflictDup 1 3 6 8)
theorem t57550_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,4,5,7,6] [] [] t57550 = true := by
  decide +kernel
def t57549 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t57549_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,4,5,7,6] [8] [] t57549 = true := by
  decide +kernel
def t57548 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t57548_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,4,5,8,6] [] [] t57548 = true := by
  decide +kernel
def t57547 : CertTree := (.advance 6 8 t94542)
theorem t57547_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,4,5,0,6] [] [] t57547 = true := by
  dsimp only [t57547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94542_ok]
  decide +kernel
def t57546 : CertTree := (.advance 6 8 t94541)
theorem t57546_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,4,5,0,6] [] [] t57546 = true := by
  dsimp only [t57546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94541_ok]
  decide +kernel
def t57545 : CertTree := (.conflictDup 1 3 6 8)
theorem t57545_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,4,5,0,6] [] [] t57545 = true := by
  decide +kernel
def t57544 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57544_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,4,5,0,6] [8] [] t57544 = true := by
  decide +kernel
def t57543 : CertTree := (.advance 6 8 t94540)
theorem t57543_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,5,8,6] [] [] t57543 = true := by
  dsimp only [t57543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94540_ok]
  decide +kernel
def t57542 : CertTree := (.advance 6 8 t94539)
theorem t57542_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,4,5,0,6] [] [] t57542 = true := by
  dsimp only [t57542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94539_ok]
  decide +kernel
def t57541 : CertTree := (.advance 6 8 t94538)
theorem t57541_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,4,5,0,6] [] [] t57541 = true := by
  dsimp only [t57541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94538_ok]
  decide +kernel
def t57540 : CertTree := (.conflictDup 1 3 6 8)
theorem t57540_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,4,5,0,6] [] [] t57540 = true := by
  decide +kernel
def t57539 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57539_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,5,0,6] [8] [] t57539 = true := by
  decide +kernel
def t57538 : CertTree := (.advance 6 8 t94537)
theorem t57538_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,5,8,6] [] [] t57538 = true := by
  dsimp only [t57538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94537_ok]
  decide +kernel
def t57537 : CertTree := (.advance 6 8 t94536)
theorem t57537_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,4,5,0,6] [] [] t57537 = true := by
  dsimp only [t57537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94536_ok]
  decide +kernel
def t57536 : CertTree := (.advance 6 8 t94535)
theorem t57536_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,4,5,0,6] [] [] t57536 = true := by
  dsimp only [t57536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94535_ok]
  decide +kernel
def t57535 : CertTree := (.conflictDup 1 3 6 8)
theorem t57535_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,4,5,0,6] [] [] t57535 = true := by
  decide +kernel
def t57534 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57534_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,5,0,6] [8] [] t57534 = true := by
  decide +kernel
def t57533 : CertTree := (.advance 6 8 t94534)
theorem t57533_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,5,8,7] [] [] t57533 = true := by
  dsimp only [t57533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94534_ok]
  decide +kernel
def t57532 : CertTree := (.dual 9999 [(1333,p 0x2a5250292712930f24418820c2),(667,p 0x1294891c318818c2)] [])
theorem t57532_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,4,5,0,7] [] [] t57532 = true := by
  decide +kernel
def t57531 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t57531_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,4,5,0,7] [] [] t57531 = true := by
  decide +kernel
def t57530 : CertTree := (.conflictDup 1 3 6 8)
theorem t57530_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,4,5,0,7] [] [] t57530 = true := by
  decide +kernel
def t57529 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57529_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,5,0,7] [8] [] t57529 = true := by
  decide +kernel
def t57528 : CertTree := (.advance 6 8 t94533)
theorem t57528_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,5,7,8] [] [] t57528 = true := by
  dsimp only [t57528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94533_ok]
  decide +kernel
def t57527 : CertTree := (.conflictDup 5 7 7 9)
theorem t57527_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,4,5,7,0] [] [] t57527 = true := by
  decide +kernel
def t57526 : CertTree := (.dual 9999 [(690,p 0xa94a48a520528e548314398834518828c2),(344,p 0xa94a48a520528e44731439882c518828c2),(5173,p 0x5294)] [])
theorem t57526_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,4,5,7,0] [] [] t57526 = true := by
  decide +kernel
def t57525 : CertTree := (.conflictDup 1 3 6 8)
theorem t57525_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,4,5,7,0] [] [] t57525 = true := by
  decide +kernel
def t57524 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57524_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,5,7,0] [8] [] t57524 = true := by
  decide +kernel
def t57523 : CertTree := (.advance 6 8 t94532)
theorem t57523_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,5,8,7] [] [] t57523 = true := by
  dsimp only [t57523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94532_ok]
  decide +kernel
def t57522 : CertTree := (.dual 4999 [(128,p 0x54a4a0524e25262239482c518828c2),(513,p 0x54a4a0524e25261e394824418820c2),(128,p 0x2a4a5025271e314824418820c2)] [])
theorem t57522_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,4,5,0,7] [] [] t57522 = true := by
  decide +kernel
def t57521 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t57521_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,4,5,0,7] [] [] t57521 = true := by
  decide +kernel
def t57520 : CertTree := (.conflictDup 1 3 6 8)
theorem t57520_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,4,5,0,7] [] [] t57520 = true := by
  decide +kernel
def t57519 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57519_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,5,0,7] [8] [] t57519 = true := by
  decide +kernel
def t29525 : CertTree := (.branch false t57549 [(2,t57550),(3,t57551),(4,t57552),(5,t57553)])
theorem t29525_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,5,7,6] [] [] t29525 = true := by
  dsimp only [t29525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57549_ok,t57550_ok,t57551_ok,t57552_ok,t57553_ok]
  decide +kernel
def t29524 : CertTree := (.branch false t57544 [(2,t57545),(3,t57546),(4,t57547),(8,t57548)])
theorem t29524_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,4,5,0,6] [] [] t29524 = true := by
  dsimp only [t29524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57544_ok,t57545_ok,t57546_ok,t57547_ok,t57548_ok]
  decide +kernel
def t29523 : CertTree := (.branch false t57539 [(2,t57540),(3,t57541),(5,t57542),(8,t57543)])
theorem t29523_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,4,5,0,6] [] [] t29523 = true := by
  dsimp only [t29523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57539_ok,t57540_ok,t57541_ok,t57542_ok,t57543_ok]
  decide +kernel
def t29522 : CertTree := (.branch false t57534 [(2,t57535),(4,t57536),(5,t57537),(8,t57538)])
theorem t29522_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,4,5,0,6] [] [] t29522 = true := by
  dsimp only [t29522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57534_ok,t57535_ok,t57536_ok,t57537_ok,t57538_ok]
  decide +kernel
def t29521 : CertTree := (.dual 10000 [(3333,p 0xa4a47962108),(3334,p 0x94a46962108),(3333,p 0x162108)] [])
theorem t29521_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,4,5,0,6] [] [] t29521 = true := by
  decide +kernel
def t29520 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t29520_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,5,0,6] [7] [] t29520 = true := by
  decide +kernel
def t29519 : CertTree := (.branch false t57529 [(2,t57530),(3,t57531),(5,t57532),(8,t57533)])
theorem t29519_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,5,0,7] [] [] t29519 = true := by
  dsimp only [t29519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57529_ok,t57530_ok,t57531_ok,t57532_ok,t57533_ok]
  decide +kernel
def t29518 : CertTree := (.branch false t57524 [(2,t57525),(3,t57526),(5,t57527),(9,t57528)])
theorem t29518_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,5,7,0] [] [] t29518 = true := by
  dsimp only [t29518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57524_ok,t57525_ok,t57526_ok,t57527_ok,t57528_ok]
  decide +kernel
def t29517 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29517_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,4,5,0,0] [] [] t29517 = true := by
  decide +kernel
def t29516 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29516_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,4,5,0,0] [] [] t29516 = true := by
  decide +kernel
def t29515 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e54831478c41852082902),(2,p 0x1554a4a0524e44731468a41842082102),(2,p 0xaaa52503c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t29515_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,4,5,0,0] [] [] t29515 = true := by
  decide +kernel
def t29514 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t29514_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,5,0,0] [7] [] t29514 = true := by
  decide +kernel
def t29513 : CertTree := (.branch false t57519 [(2,t57520),(4,t57521),(5,t57522),(8,t57523)])
theorem t29513_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,5,0,7] [] [] t29513 = true := by
  dsimp only [t29513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57519_ok,t57520_ok,t57521_ok,t57522_ok,t57523_ok]
  decide +kernel
def t29512 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c89e314824418820c2),(1666,p 0xa528294a)] [])
theorem t29512_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,5,7,0] [] [] t29512 = true := by
  decide +kernel
def t29511 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29511_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,4,5,0,0] [] [] t29511 = true := by
  decide +kernel
def t29510 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29510_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,4,5,0,0] [] [] t29510 = true := by
  decide +kernel
def t29509 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e5511ca40c51852882942),(2,p 0x55529281493913c62902946),(2,p 0x1554a4a079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t29509_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,4,5,0,0] [] [] t29509 = true := by
  decide +kernel
def t29508 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t29508_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,5,0,0] [7] [] t29508 = true := by
  decide +kernel
def t12241 : CertTree := (.branch false t29520 [(2,t29521),(3,t29522),(4,t29523),(5,t29524),(8,t29525)])
theorem t12241_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,5,0,6] [] [] t12241 = true := by
  dsimp only [t12241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29520_ok,t29521_ok,t29522_ok,t29523_ok,t29524_ok,t29525_ok]
  decide +kernel
def t12240 : CertTree := (.dual 9 [(1,p 0x2a5292294814a3933cb24418820c2),(1,p 0x15294914a40f34b1c318818c2),(2,p 0x294a162108)] [])
theorem t12240_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,5,6,0] [] [] t12240 = true := by
  decide +kernel
def t12239 : CertTree := (.dual 9999 [(294,p 0x2aa94940a49c524c44f34518828c2),(882,p 0x2aa94940a49c524c44f24418820c2),(589,p 0x2a4a522c91c318818c2)] [])
theorem t12239_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,4,5,0,0] [] [] t12239 = true := by
  decide +kernel
def t12238 : CertTree := (.branch false t29514 [(2,t29515),(3,t29516),(5,t29517),(8,t29518),(9,t29519)])
theorem t12238_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,4,5,0,0] [] [] t12238 = true := by
  dsimp only [t12238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29514_ok,t29515_ok,t29516_ok,t29517_ok,t29518_ok,t29519_ok]
  decide +kernel
def t12237 : CertTree := (.branch false t29508 [(2,t29509),(4,t29510),(5,t29511),(8,t29512),(9,t29513)])
theorem t12237_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,4,5,0,0] [] [] t12237 = true := by
  dsimp only [t12237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29508_ok,t29509_ok,t29510_ok,t29511_ok,t29512_ok,t29513_ok]
  decide +kernel
def t12236 : CertTree := (.conflictDup 0 3 6 8)
theorem t12236_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,4,5,0,0] [] [] t12236 = true := by
  decide +kernel
def t12235 : CertTree := (.dual 30 [(1,p 0x555292814939544f34518828c2),(2,p 0x55529281493913cd2c418820c2),(2,p 0x2aa94940f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t12235_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,5,0,0] [6] [] t12235 = true := by
  decide +kernel
def t3835 : CertTree := (.dual 10002 [(1429,p 0x55529282689a58a41842082102),(1428,p 0x5532528226962108),(2857,p 0x294a1a294a),(1429,p 0x5294)] [])
theorem t3835_ok : checkTreeNode 11 72 6 [2,1,5,0,0,0,0,4,0,0] [] [] t3835 = true := by
  decide +kernel
def t3834 : CertTree := (.dual 30 [(1,p 0xaaa525055544f34518828c2),(2,p 0xaaa52505513cd2c418820c2),(2,p 0xaaa52503cf34b1c318818c2),(1,p 0x1529291e6962108),(9,p 0x5294)] [])
theorem t3834_ok : checkTreeNode 11 72 6 [2,1,0,0,0,0,0,4,0,0] [5] [] t3834 = true := by
  decide +kernel
def t3831 : CertTree := (.branch false t12235 [(2,t12236),(3,t12237),(4,t12238),(5,t12239),(8,t12240),(9,t12241)])
theorem t3831_ok : checkTreeNode 11 72 6 [2,1,0,0,0,0,4,5,0,0] [] [] t3831 = true := by
  dsimp only [t3831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12235_ok,t12236_ok,t12237_ok,t12238_ok,t12239_ok,t12240_ok,t12241_ok]
  decide +kernel
end Pure11L72
