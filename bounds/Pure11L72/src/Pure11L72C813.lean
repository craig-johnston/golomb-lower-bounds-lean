import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229423 : CertTree := (.conflictDup 0 4 6 9)
theorem t229423_ok : checkTreeNode 11 72 17 [2,1,9,16,5,6,8,7,13,4] [] [] t229423 = true := by
  decide +kernel
def t229422 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229422_ok : checkTreeNode 11 72 17 [2,1,9,0,5,6,8,7,13,4] [16] [] t229422 = true := by
  decide +kernel
def t229421 : CertTree := (.conflictDup 2 5 7 10)
theorem t229421_ok : checkTreeNode 11 72 17 [2,1,9,13,5,6,8,7,16,4] [] [] t229421 = true := by
  decide +kernel
def t229420 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t229420_ok : checkTreeNode 11 72 17 [2,1,9,13,5,6,8,7,0,4] [16] [] t229420 = true := by
  decide +kernel
def t227530 : CertTree := (.branch false t229422 [(3,t229423)])
theorem t227530_ok : checkTreeNode 11 72 16 [2,1,9,0,5,6,8,7,13,4] [] [] t227530 = true := by
  dsimp only [t227530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229422_ok,t229423_ok]
  decide +kernel
def t227529 : CertTree := (.branch false t229420 [(8,t229421)])
theorem t227529_ok : checkTreeNode 11 72 16 [2,1,9,13,5,6,8,7,0,4] [] [] t227529 = true := by
  dsimp only [t227529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229420_ok,t229421_ok]
  decide +kernel
def t223965 : CertTree := (.advance 6 8 t227530)
theorem t223965_ok : checkTreeNode 11 72 15 [2,1,9,0,5,6,8,7,13,4] [] [] t223965 = true := by
  dsimp only [t223965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227530_ok]
  decide +kernel
def t223964 : CertTree := (.advance 6 8 t227529)
theorem t223964_ok : checkTreeNode 11 72 15 [2,1,9,13,5,6,8,7,0,4] [] [] t223964 = true := by
  dsimp only [t223964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227529_ok]
  decide +kernel
def t215549 : CertTree := (.conflictDup 0 4 6 9)
theorem t215549_ok : checkTreeNode 11 72 14 [2,1,13,9,5,6,10,7,8,4] [] [] t215549 = true := by
  decide +kernel
def t215548 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215548_ok : checkTreeNode 11 72 14 [2,1,0,9,5,6,10,7,8,4] [13] [] t215548 = true := by
  decide +kernel
def t215547 : CertTree := (.advance 5 7 t223965)
theorem t215547_ok : checkTreeNode 11 72 14 [2,1,9,0,5,6,8,7,13,4] [] [] t215547 = true := by
  dsimp only [t215547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223965_ok]
  decide +kernel
def t215546 : CertTree := (.advance 5 7 t223964)
theorem t215546_ok : checkTreeNode 11 72 14 [2,1,9,13,5,6,8,7,0,4] [] [] t215546 = true := by
  dsimp only [t215546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223964_ok]
  decide +kernel
def t215545 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215545_ok : checkTreeNode 11 72 14 [2,1,9,0,5,6,8,7,0,4] [13] [] t215545 = true := by
  decide +kernel
def t215544 : CertTree := (.conflictDup 0 4 7 10)
theorem t215544_ok : checkTreeNode 11 72 14 [2,1,13,6,5,9,7,10,8,4] [] [] t215544 = true := by
  decide +kernel
def t215543 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t215543_ok : checkTreeNode 11 72 14 [2,1,0,6,5,9,7,10,8,4] [13] [] t215543 = true := by
  decide +kernel
def t215542 : CertTree := (.conflictDup 1 3 8 10)
theorem t215542_ok : checkTreeNode 11 72 14 [2,1,13,6,5,7,8,9,10,4] [] [] t215542 = true := by
  decide +kernel
def t215541 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215541_ok : checkTreeNode 11 72 14 [2,1,0,6,5,7,8,9,10,4] [13] [] t215541 = true := by
  decide +kernel
def t198441 : CertTree := (.branch false t215548 [(2,t215549)])
theorem t198441_ok : checkTreeNode 11 72 13 [2,1,0,9,5,6,10,7,8,4] [] [] t198441 = true := by
  dsimp only [t198441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215548_ok,t215549_ok]
  decide +kernel
def t198440 : CertTree := (.branch false t215545 [(3,t215546),(8,t215547)])
theorem t198440_ok : checkTreeNode 11 72 13 [2,1,9,0,5,6,8,7,0,4] [] [] t198440 = true := by
  dsimp only [t198440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215545_ok,t215546_ok,t215547_ok]
  decide +kernel
def t198439 : CertTree := (.conflictDup 1 4 7 10)
theorem t198439_ok : checkTreeNode 11 72 13 [2,1,12,8,5,6,9,7,10,4] [] [] t198439 = true := by
  decide +kernel
def t198438 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198438_ok : checkTreeNode 11 72 13 [2,1,0,8,5,6,9,7,10,4] [12] [] t198438 = true := by
  decide +kernel
def t198437 : CertTree := (.branch false t215543 [(2,t215544)])
theorem t198437_ok : checkTreeNode 11 72 13 [2,1,0,6,5,9,7,10,8,4] [] [] t198437 = true := by
  dsimp only [t198437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215543_ok,t215544_ok]
  decide +kernel
def t198436 : CertTree := (.branch false t215541 [(2,t215542)])
theorem t198436_ok : checkTreeNode 11 72 13 [2,1,0,6,5,7,8,9,10,4] [] [] t198436 = true := by
  dsimp only [t198436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215541_ok,t215542_ok]
  decide +kernel
def t170911 : CertTree := (.advance 8 10 t198441)
theorem t170911_ok : checkTreeNode 11 72 12 [2,1,0,9,5,6,10,7,8,4] [] [] t170911 = true := by
  dsimp only [t170911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198441_ok]
  decide +kernel
def t170910 : CertTree := (.advance 0 3 t198440)
theorem t170910_ok : checkTreeNode 11 72 12 [2,1,9,0,5,6,8,7,0,4] [] [] t170910 = true := by
  dsimp only [t170910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198440_ok]
  decide +kernel
def t170909 : CertTree := (.branch false t198438 [(2,t198439)])
theorem t170909_ok : checkTreeNode 11 72 12 [2,1,0,8,5,6,9,7,10,4] [] [] t170909 = true := by
  dsimp only [t170909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198438_ok,t198439_ok]
  decide +kernel
def t170908 : CertTree := (.advance 8 10 t198437)
theorem t170908_ok : checkTreeNode 11 72 12 [2,1,0,6,5,9,7,10,8,4] [] [] t170908 = true := by
  dsimp only [t170908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198437_ok]
  decide +kernel
def t170907 : CertTree := (.advance 4 6 t198436)
theorem t170907_ok : checkTreeNode 11 72 12 [2,1,0,6,5,7,8,9,10,4] [] [] t170907 = true := by
  dsimp only [t170907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198436_ok]
  decide +kernel
def t135084 : CertTree := (.advance 4 6 t170911)
theorem t135084_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,10,7,8,4] [] [] t135084 = true := by
  dsimp only [t135084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170911_ok]
  decide +kernel
def t135083 : CertTree := (.conflictDup 2 4 7 10)
theorem t135083_ok : checkTreeNode 11 72 11 [2,1,10,9,5,6,0,7,8,4] [] [] t135083 = true := by
  decide +kernel
def t135082 : CertTree := (.dual 10006 [(556,p 0xa94730a39441c834618830c2),(1111,p 0x1e39cc1c318818c2)] [])
theorem t135082_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,0,7,8,4] [10] [] t135082 = true := by
  decide +kernel
def t135081 : CertTree := (.conflictDup 3 5 6 8)
theorem t135081_ok : checkTreeNode 11 72 11 [2,1,0,10,5,6,8,7,9,4] [] [] t135081 = true := by
  decide +kernel
def t135080 : CertTree := (.conflictDup 0 3 8 10)
theorem t135080_ok : checkTreeNode 11 72 11 [2,1,10,0,5,6,8,7,9,4] [] [] t135080 = true := by
  decide +kernel
def t135079 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135079_ok : checkTreeNode 11 72 11 [2,1,0,0,5,6,8,7,9,4] [10] [] t135079 = true := by
  decide +kernel
def t135078 : CertTree := (.advance 4 6 t170910)
theorem t135078_ok : checkTreeNode 11 72 11 [2,1,9,0,5,6,8,7,0,4] [] [] t135078 = true := by
  dsimp only [t135078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170910_ok]
  decide +kernel
def t135077 : CertTree := (.advance 4 6 t170909)
theorem t135077_ok : checkTreeNode 11 72 11 [2,1,0,8,5,6,9,7,10,4] [] [] t135077 = true := by
  dsimp only [t135077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170909_ok]
  decide +kernel
def t135076 : CertTree := (.conflictDup 1 3 4 6)
theorem t135076_ok : checkTreeNode 11 72 11 [2,1,10,8,5,6,9,7,0,4] [] [] t135076 = true := by
  decide +kernel
def t135075 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135075_ok : checkTreeNode 11 72 11 [2,1,0,8,5,6,9,7,0,4] [10] [] t135075 = true := by
  decide +kernel
def t135074 : CertTree := (.conflictDup 3 6 7 10)
theorem t135074_ok : checkTreeNode 11 72 11 [2,1,0,10,5,6,7,9,8,4] [] [] t135074 = true := by
  decide +kernel
def t135073 : CertTree := (.conflictDup 0 3 5 7)
theorem t135073_ok : checkTreeNode 11 72 11 [2,1,10,0,5,6,7,9,8,4] [] [] t135073 = true := by
  decide +kernel
def t135072 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135072_ok : checkTreeNode 11 72 11 [2,1,0,0,5,6,7,9,8,4] [10] [] t135072 = true := by
  decide +kernel
def t135071 : CertTree := (.conflictDup 4 7 7 9)
theorem t135071_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,7,10,8,4] [] [] t135071 = true := by
  decide +kernel
def t135070 : CertTree := (.conflictDup 0 3 5 7)
theorem t135070_ok : checkTreeNode 11 72 11 [2,1,10,9,5,6,7,0,8,4] [] [] t135070 = true := by
  decide +kernel
def t135069 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135069_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,7,0,8,4] [10] [] t135069 = true := by
  decide +kernel
def t135068 : CertTree := (.conflictDup 3 5 8 10)
theorem t135068_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,7,8,10,4] [] [] t135068 = true := by
  decide +kernel
def t135067 : CertTree := (.conflictDup 0 3 5 7)
theorem t135067_ok : checkTreeNode 11 72 11 [2,1,10,9,5,6,7,8,0,4] [] [] t135067 = true := by
  decide +kernel
def t135066 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135066_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,7,8,0,4] [10] [] t135066 = true := by
  decide +kernel
def t135065 : CertTree := (.conflictDup 4 7 7 10)
theorem t135065_ok : checkTreeNode 11 72 11 [2,1,0,7,5,6,10,8,9,4] [] [] t135065 = true := by
  decide +kernel
def t135064 : CertTree := (.conflictDup 0 3 8 10)
theorem t135064_ok : checkTreeNode 11 72 11 [2,1,10,7,5,6,0,8,9,4] [] [] t135064 = true := by
  decide +kernel
def t135063 : CertTree := (.dual 10006 [(556,p 0xa94730a39441c834618830c2),(1111,p 0x1e39cc1c318818c2)] [])
theorem t135063_ok : checkTreeNode 11 72 11 [2,1,0,7,5,6,0,8,9,4] [10] [] t135063 = true := by
  decide +kernel
def t135062 : CertTree := (.conflictDup 3 6 7 9)
theorem t135062_ok : checkTreeNode 11 72 11 [2,1,0,7,5,6,9,8,10,4] [] [] t135062 = true := by
  decide +kernel
def t135061 : CertTree := (.conflictDup 2 4 6 8)
theorem t135061_ok : checkTreeNode 11 72 11 [2,1,10,7,5,6,9,8,0,4] [] [] t135061 = true := by
  decide +kernel
def t135060 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135060_ok : checkTreeNode 11 72 11 [2,1,0,7,5,6,9,8,0,4] [10] [] t135060 = true := by
  decide +kernel
def t135059 : CertTree := (.conflictDup 4 7 7 9)
theorem t135059_ok : checkTreeNode 11 72 11 [2,1,0,7,5,6,8,10,9,4] [] [] t135059 = true := by
  decide +kernel
def t135058 : CertTree := (.conflictDup 0 3 8 10)
theorem t135058_ok : checkTreeNode 11 72 11 [2,1,10,7,5,6,8,0,9,4] [] [] t135058 = true := by
  decide +kernel
def t135057 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135057_ok : checkTreeNode 11 72 11 [2,1,0,7,5,6,8,0,9,4] [10] [] t135057 = true := by
  decide +kernel
def t135056 : CertTree := (.conflictDup 5 7 8 10)
theorem t135056_ok : checkTreeNode 11 72 11 [2,1,0,7,5,6,8,9,10,4] [] [] t135056 = true := by
  decide +kernel
def t135055 : CertTree := (.conflictDup 2 4 6 8)
theorem t135055_ok : checkTreeNode 11 72 11 [2,1,10,7,5,6,8,9,0,4] [] [] t135055 = true := by
  decide +kernel
def t135054 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135054_ok : checkTreeNode 11 72 11 [2,1,0,7,5,6,8,9,0,4] [10] [] t135054 = true := by
  decide +kernel
def t135053 : CertTree := (.conflictDup 5 7 7 10)
theorem t135053_ok : checkTreeNode 11 72 11 [2,1,0,6,5,10,9,7,8,4] [] [] t135053 = true := by
  decide +kernel
def t135052 : CertTree := (.conflictDup 0 4 7 10)
theorem t135052_ok : checkTreeNode 11 72 11 [2,1,10,6,5,0,9,7,8,4] [] [] t135052 = true := by
  decide +kernel
def t135051 : CertTree := (.dual 10 [(1,p 0x44731431882c518828c2),(1,p 0x34631418c6),(2,p 0x318c)] [])
theorem t135051_ok : checkTreeNode 11 72 11 [2,1,0,6,5,0,9,7,8,4] [10] [] t135051 = true := by
  decide +kernel
def t135050 : CertTree := (.conflictDup 5 7 7 10)
theorem t135050_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,10,7,8,4] [] [] t135050 = true := by
  decide +kernel
def t135049 : CertTree := (.conflictDup 0 4 7 10)
theorem t135049_ok : checkTreeNode 11 72 11 [2,1,10,6,5,9,0,7,8,4] [] [] t135049 = true := by
  decide +kernel
def t135048 : CertTree := (.dual 10 [(1,p 0x54839839ca2c518828c2),(1,p 0x739c18c6),(2,p 0x39ce)] [])
theorem t135048_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,0,7,8,4] [10] [] t135048 = true := by
  decide +kernel
def t135047 : CertTree := (.conflictDup 4 6 6 8)
theorem t135047_ok : checkTreeNode 11 72 11 [2,1,0,6,5,10,8,7,9,4] [] [] t135047 = true := by
  decide +kernel
def t135046 : CertTree := (.conflictDup 0 3 8 10)
theorem t135046_ok : checkTreeNode 11 72 11 [2,1,10,6,5,0,8,7,9,4] [] [] t135046 = true := by
  decide +kernel
def t135045 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135045_ok : checkTreeNode 11 72 11 [2,1,0,6,5,0,8,7,9,4] [10] [] t135045 = true := by
  decide +kernel
def t135044 : CertTree := (.conflictDup 4 6 8 10)
theorem t135044_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,8,7,10,4] [] [] t135044 = true := by
  decide +kernel
def t135043 : CertTree := (.conflictDup 0 5 5 8)
theorem t135043_ok : checkTreeNode 11 72 11 [2,1,10,6,5,9,8,7,0,4] [] [] t135043 = true := by
  decide +kernel
def t135042 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135042_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,8,7,0,4] [10] [] t135042 = true := by
  decide +kernel
def t135041 : CertTree := (.conflictDup 5 7 7 9)
theorem t135041_ok : checkTreeNode 11 72 11 [2,1,0,6,5,8,9,7,10,4] [] [] t135041 = true := by
  decide +kernel
def t135040 : CertTree := (.conflictDup 2 4 6 8)
theorem t135040_ok : checkTreeNode 11 72 11 [2,1,10,6,5,8,9,7,0,4] [] [] t135040 = true := by
  decide +kernel
def t135039 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135039_ok : checkTreeNode 11 72 11 [2,1,0,6,5,8,9,7,0,4] [10] [] t135039 = true := by
  decide +kernel
def t135038 : CertTree := (.conflictDup 3 6 7 10)
theorem t135038_ok : checkTreeNode 11 72 11 [2,1,0,6,5,10,7,9,8,4] [] [] t135038 = true := by
  decide +kernel
def t135037 : CertTree := (.conflictDup 2 5 7 10)
theorem t135037_ok : checkTreeNode 11 72 11 [2,1,10,6,5,0,7,9,8,4] [] [] t135037 = true := by
  decide +kernel
def t135036 : CertTree := (.dual 10 [(1,p 0x44731431882c518828c2),(1,p 0x34631418c6),(2,p 0x318c)] [])
theorem t135036_ok : checkTreeNode 11 72 11 [2,1,0,6,5,0,7,9,8,4] [10] [] t135036 = true := by
  decide +kernel
def t135035 : CertTree := (.advance 3 5 t170908)
theorem t135035_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,7,10,8,4] [] [] t135035 = true := by
  dsimp only [t135035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170908_ok]
  decide +kernel
def t135034 : CertTree := (.conflictDup 2 4 5 7)
theorem t135034_ok : checkTreeNode 11 72 11 [2,1,10,6,5,9,7,0,8,4] [] [] t135034 = true := by
  decide +kernel
def t135033 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t135033_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,7,0,8,4] [10] [] t135033 = true := by
  decide +kernel
def t135032 : CertTree := (.conflictDup 3 6 7 10)
theorem t135032_ok : checkTreeNode 11 72 11 [2,1,0,6,5,10,7,8,9,4] [] [] t135032 = true := by
  decide +kernel
def t135031 : CertTree := (.conflictDup 0 3 8 10)
theorem t135031_ok : checkTreeNode 11 72 11 [2,1,10,6,5,0,7,8,9,4] [] [] t135031 = true := by
  decide +kernel
def t135030 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135030_ok : checkTreeNode 11 72 11 [2,1,0,6,5,0,7,8,9,4] [10] [] t135030 = true := by
  decide +kernel
def t135029 : CertTree := (.conflictDup 4 6 8 10)
theorem t135029_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,7,8,10,4] [] [] t135029 = true := by
  decide +kernel
def t135028 : CertTree := (.conflictDup 0 5 5 8)
theorem t135028_ok : checkTreeNode 11 72 11 [2,1,10,6,5,9,7,8,0,4] [] [] t135028 = true := by
  decide +kernel
def t135027 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135027_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,7,8,0,4] [10] [] t135027 = true := by
  decide +kernel
def t135026 : CertTree := (.conflictDup 3 6 7 9)
theorem t135026_ok : checkTreeNode 11 72 11 [2,1,0,6,5,8,7,9,10,4] [] [] t135026 = true := by
  decide +kernel
def t135025 : CertTree := (.conflictDup 2 4 6 8)
theorem t135025_ok : checkTreeNode 11 72 11 [2,1,10,6,5,8,7,9,0,4] [] [] t135025 = true := by
  decide +kernel
def t135024 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135024_ok : checkTreeNode 11 72 11 [2,1,0,6,5,8,7,9,0,4] [10] [] t135024 = true := by
  decide +kernel
def t135023 : CertTree := (.conflictDup 5 7 7 9)
theorem t135023_ok : checkTreeNode 11 72 11 [2,1,0,6,5,7,10,8,9,4] [] [] t135023 = true := by
  decide +kernel
def t135022 : CertTree := (.conflictDup 0 3 8 10)
theorem t135022_ok : checkTreeNode 11 72 11 [2,1,10,6,5,7,0,8,9,4] [] [] t135022 = true := by
  decide +kernel
def t135021 : CertTree := (.dual 10006 [(556,p 0xa94730a39441c834618830c2),(1111,p 0x1e39cc1c318818c2)] [])
theorem t135021_ok : checkTreeNode 11 72 11 [2,1,0,6,5,7,0,8,9,4] [10] [] t135021 = true := by
  decide +kernel
def t135020 : CertTree := (.conflictDup 3 6 7 9)
theorem t135020_ok : checkTreeNode 11 72 11 [2,1,0,6,5,7,9,8,10,4] [] [] t135020 = true := by
  decide +kernel
def t135019 : CertTree := (.conflictDup 1 4 6 8)
theorem t135019_ok : checkTreeNode 11 72 11 [2,1,10,6,5,7,9,8,0,4] [] [] t135019 = true := by
  decide +kernel
def t135018 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135018_ok : checkTreeNode 11 72 11 [2,1,0,6,5,7,9,8,0,4] [10] [] t135018 = true := by
  decide +kernel
def t135017 : CertTree := (.conflictDup 3 6 6 8)
theorem t135017_ok : checkTreeNode 11 72 11 [2,1,0,6,5,7,8,10,9,4] [] [] t135017 = true := by
  decide +kernel
def t135016 : CertTree := (.conflictDup 0 3 8 10)
theorem t135016_ok : checkTreeNode 11 72 11 [2,1,10,6,5,7,8,0,9,4] [] [] t135016 = true := by
  decide +kernel
def t135015 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135015_ok : checkTreeNode 11 72 11 [2,1,0,6,5,7,8,0,9,4] [10] [] t135015 = true := by
  decide +kernel
def t135014 : CertTree := (.advance 3 5 t170907)
theorem t135014_ok : checkTreeNode 11 72 11 [2,1,0,6,5,7,8,9,10,4] [] [] t135014 = true := by
  dsimp only [t135014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170907_ok]
  decide +kernel
def t135013 : CertTree := (.conflictDup 1 4 6 8)
theorem t135013_ok : checkTreeNode 11 72 11 [2,1,10,6,5,7,8,9,0,4] [] [] t135013 = true := by
  decide +kernel
def t135012 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135012_ok : checkTreeNode 11 72 11 [2,1,0,6,5,7,8,9,0,4] [10] [] t135012 = true := by
  decide +kernel
def t96092 : CertTree := (.conflictDup 5 7 7 9)
theorem t96092_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,9,7,8,4] [] [] t96092 = true := by
  decide +kernel
def t96091 : CertTree := (.branch false t135082 [(2,t135083),(6,t135084)])
theorem t96091_ok : checkTreeNode 11 72 10 [2,1,0,9,5,6,0,7,8,4] [] [] t96091 = true := by
  dsimp only [t96091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135082_ok,t135083_ok,t135084_ok]
  decide +kernel
def t96090 : CertTree := (.conflictDup 0 3 8 10)
theorem t96090_ok : checkTreeNode 11 72 10 [2,1,9,0,5,6,0,7,8,4] [] [] t96090 = true := by
  decide +kernel
def t96089 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t96089_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,0,7,8,4] [9] [] t96089 = true := by
  decide +kernel
def t96088 : CertTree := (.branch false t135079 [(2,t135080),(3,t135081)])
theorem t96088_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,8,7,9,4] [] [] t96088 = true := by
  dsimp only [t96088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135079_ok,t135080_ok,t135081_ok]
  decide +kernel
def t96087 : CertTree := (.conflictDup 3 5 5 7)
theorem t96087_ok : checkTreeNode 11 72 10 [2,1,0,9,5,6,8,7,0,4] [] [] t96087 = true := by
  decide +kernel
def t96086 : CertTree := (.advance 1 3 t135078)
theorem t96086_ok : checkTreeNode 11 72 10 [2,1,9,0,5,6,8,7,0,4] [] [] t96086 = true := by
  dsimp only [t96086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135078_ok]
  decide +kernel
def t96085 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96085_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,8,7,0,4] [9] [] t96085 = true := by
  decide +kernel
def t96084 : CertTree := (.conflictDup 3 5 8 10)
theorem t96084_ok : checkTreeNode 11 72 10 [2,1,0,8,5,6,0,7,9,4] [] [] t96084 = true := by
  decide +kernel
def t96083 : CertTree := (.branch false t135075 [(2,t135076),(8,t135077)])
theorem t96083_ok : checkTreeNode 11 72 10 [2,1,0,8,5,6,9,7,0,4] [] [] t96083 = true := by
  dsimp only [t96083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135075_ok,t135076_ok,t135077_ok]
  decide +kernel
def t96082 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t96082_ok : checkTreeNode 11 72 10 [2,1,9,8,5,6,0,7,0,4] [] [] t96082 = true := by
  decide +kernel
def t96081 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t96081_ok : checkTreeNode 11 72 10 [2,1,0,8,5,6,0,7,0,4] [9] [] t96081 = true := by
  decide +kernel
def t96080 : CertTree := (.branch false t135072 [(2,t135073),(3,t135074)])
theorem t96080_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,7,9,8,4] [] [] t96080 = true := by
  dsimp only [t96080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135072_ok,t135073_ok,t135074_ok]
  decide +kernel
def t96079 : CertTree := (.branch false t135069 [(2,t135070),(7,t135071)])
theorem t96079_ok : checkTreeNode 11 72 10 [2,1,0,9,5,6,7,0,8,4] [] [] t96079 = true := by
  dsimp only [t96079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135069_ok,t135070_ok,t135071_ok]
  decide +kernel
def t96078 : CertTree := (.conflictDup 0 3 8 10)
theorem t96078_ok : checkTreeNode 11 72 10 [2,1,9,0,5,6,7,0,8,4] [] [] t96078 = true := by
  decide +kernel
def t96077 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t96077_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,7,0,8,4] [9] [] t96077 = true := by
  decide +kernel
def t96076 : CertTree := (.conflictDup 5 7 8 10)
theorem t96076_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,7,8,9,4] [] [] t96076 = true := by
  decide +kernel
def t96075 : CertTree := (.branch false t135066 [(2,t135067),(8,t135068)])
theorem t96075_ok : checkTreeNode 11 72 10 [2,1,0,9,5,6,7,8,0,4] [] [] t96075 = true := by
  dsimp only [t96075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135066_ok,t135067_ok,t135068_ok]
  decide +kernel
def t96074 : CertTree := (.dual 10000 [(3333,p 0xa4a42908),(3334,p 0x94a42108)] [])
theorem t96074_ok : checkTreeNode 11 72 10 [2,1,9,0,5,6,7,8,0,4] [] [] t96074 = true := by
  decide +kernel
def t96073 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96073_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,7,8,0,4] [9] [] t96073 = true := by
  decide +kernel
def t96072 : CertTree := (.branch false t135063 [(2,t135064),(6,t135065)])
theorem t96072_ok : checkTreeNode 11 72 10 [2,1,0,7,5,6,0,8,9,4] [] [] t96072 = true := by
  dsimp only [t96072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135063_ok,t135064_ok,t135065_ok]
  decide +kernel
def t96071 : CertTree := (.branch false t135060 [(2,t135061),(8,t135062)])
theorem t96071_ok : checkTreeNode 11 72 10 [2,1,0,7,5,6,9,8,0,4] [] [] t96071 = true := by
  dsimp only [t96071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135060_ok,t135061_ok,t135062_ok]
  decide +kernel
def t96070 : CertTree := (.conflictDup 0 3 3 5)
theorem t96070_ok : checkTreeNode 11 72 10 [2,1,9,7,5,6,0,8,0,4] [] [] t96070 = true := by
  decide +kernel
def t96069 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t96069_ok : checkTreeNode 11 72 10 [2,1,0,7,5,6,0,8,0,4] [9] [] t96069 = true := by
  decide +kernel
def t96068 : CertTree := (.branch false t135057 [(2,t135058),(7,t135059)])
theorem t96068_ok : checkTreeNode 11 72 10 [2,1,0,7,5,6,8,0,9,4] [] [] t96068 = true := by
  dsimp only [t96068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135057_ok,t135058_ok,t135059_ok]
  decide +kernel
def t96067 : CertTree := (.branch false t135054 [(2,t135055),(8,t135056)])
theorem t96067_ok : checkTreeNode 11 72 10 [2,1,0,7,5,6,8,9,0,4] [] [] t96067 = true := by
  dsimp only [t96067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135054_ok,t135055_ok,t135056_ok]
  decide +kernel
def t96066 : CertTree := (.conflictDup 0 4 4 7)
theorem t96066_ok : checkTreeNode 11 72 10 [2,1,9,7,5,6,8,0,0,4] [] [] t96066 = true := by
  decide +kernel
def t96065 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96065_ok : checkTreeNode 11 72 10 [2,1,0,7,5,6,8,0,0,4] [9] [] t96065 = true := by
  decide +kernel
def t96064 : CertTree := (.branch false t135051 [(2,t135052),(5,t135053)])
theorem t96064_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,9,7,8,4] [] [] t96064 = true := by
  dsimp only [t96064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135051_ok,t135052_ok,t135053_ok]
  decide +kernel
def t96063 : CertTree := (.branch false t135048 [(2,t135049),(6,t135050)])
theorem t96063_ok : checkTreeNode 11 72 10 [2,1,0,6,5,9,0,7,8,4] [] [] t96063 = true := by
  dsimp only [t96063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135048_ok,t135049_ok,t135050_ok]
  decide +kernel
def t96062 : CertTree := (.conflictDup 0 3 8 10)
theorem t96062_ok : checkTreeNode 11 72 10 [2,1,9,6,5,0,0,7,8,4] [] [] t96062 = true := by
  decide +kernel
def t96061 : CertTree := (.dual 10 [(1,p 0x15448314398834518828c2),(1,p 0x1e318c)] [])
theorem t96061_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,0,7,8,4] [9] [] t96061 = true := by
  decide +kernel
def t96060 : CertTree := (.branch false t135045 [(2,t135046),(5,t135047)])
theorem t96060_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,8,7,9,4] [] [] t96060 = true := by
  dsimp only [t96060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135045_ok,t135046_ok,t135047_ok]
  decide +kernel
def t96059 : CertTree := (.branch false t135042 [(2,t135043),(8,t135044)])
theorem t96059_ok : checkTreeNode 11 72 10 [2,1,0,6,5,9,8,7,0,4] [] [] t96059 = true := by
  dsimp only [t96059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135042_ok,t135043_ok,t135044_ok]
  decide +kernel
def t96058 : CertTree := (.conflictDup 2 4 6 8)
theorem t96058_ok : checkTreeNode 11 72 10 [2,1,9,6,5,0,8,7,0,4] [] [] t96058 = true := by
  decide +kernel
def t96057 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96057_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,8,7,0,4] [9] [] t96057 = true := by
  decide +kernel
def t96056 : CertTree := (.conflictDup 4 6 8 10)
theorem t96056_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,0,7,9,4] [] [] t96056 = true := by
  decide +kernel
def t96055 : CertTree := (.branch false t135039 [(2,t135040),(8,t135041)])
theorem t96055_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,9,7,0,4] [] [] t96055 = true := by
  dsimp only [t96055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135039_ok,t135040_ok,t135041_ok]
  decide +kernel
def t96054 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t96054_ok : checkTreeNode 11 72 10 [2,1,9,6,5,8,0,7,0,4] [] [] t96054 = true := by
  decide +kernel
def t96053 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t96053_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,0,7,0,4] [9] [] t96053 = true := by
  decide +kernel
def t96052 : CertTree := (.branch false t135036 [(2,t135037),(5,t135038)])
theorem t96052_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,7,9,8,4] [] [] t96052 = true := by
  dsimp only [t96052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135036_ok,t135037_ok,t135038_ok]
  decide +kernel
def t96051 : CertTree := (.branch false t135033 [(2,t135034),(7,t135035)])
theorem t96051_ok : checkTreeNode 11 72 10 [2,1,0,6,5,9,7,0,8,4] [] [] t96051 = true := by
  dsimp only [t96051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135033_ok,t135034_ok,t135035_ok]
  decide +kernel
def t96050 : CertTree := (.conflictDup 0 3 8 10)
theorem t96050_ok : checkTreeNode 11 72 10 [2,1,9,6,5,0,7,0,8,4] [] [] t96050 = true := by
  decide +kernel
def t96049 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96049_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,7,0,8,4] [9] [] t96049 = true := by
  decide +kernel
def t96048 : CertTree := (.branch false t135030 [(2,t135031),(5,t135032)])
theorem t96048_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,7,8,9,4] [] [] t96048 = true := by
  dsimp only [t96048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135030_ok,t135031_ok,t135032_ok]
  decide +kernel
def t96047 : CertTree := (.branch false t135027 [(2,t135028),(8,t135029)])
theorem t96047_ok : checkTreeNode 11 72 10 [2,1,0,6,5,9,7,8,0,4] [] [] t96047 = true := by
  dsimp only [t96047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135027_ok,t135028_ok,t135029_ok]
  decide +kernel
def t96046 : CertTree := (.conflictDup 2 4 6 8)
theorem t96046_ok : checkTreeNode 11 72 10 [2,1,9,6,5,0,7,8,0,4] [] [] t96046 = true := by
  decide +kernel
def t96045 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96045_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,7,8,0,4] [9] [] t96045 = true := by
  decide +kernel
def t96044 : CertTree := (.conflictDup 4 6 8 10)
theorem t96044_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,7,0,9,4] [] [] t96044 = true := by
  decide +kernel
def t96043 : CertTree := (.branch false t135024 [(2,t135025),(8,t135026)])
theorem t96043_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,7,9,0,4] [] [] t96043 = true := by
  dsimp only [t96043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135024_ok,t135025_ok,t135026_ok]
  decide +kernel
def t96042 : CertTree := (.conflictDup 2 4 5 7)
theorem t96042_ok : checkTreeNode 11 72 10 [2,1,9,6,5,8,7,0,0,4] [] [] t96042 = true := by
  decide +kernel
def t96041 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96041_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,7,0,0,4] [9] [] t96041 = true := by
  decide +kernel
def t96040 : CertTree := (.branch false t135021 [(2,t135022),(6,t135023)])
theorem t96040_ok : checkTreeNode 11 72 10 [2,1,0,6,5,7,0,8,9,4] [] [] t96040 = true := by
  dsimp only [t96040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135021_ok,t135022_ok,t135023_ok]
  decide +kernel
def t96039 : CertTree := (.branch false t135018 [(2,t135019),(8,t135020)])
theorem t96039_ok : checkTreeNode 11 72 10 [2,1,0,6,5,7,9,8,0,4] [] [] t96039 = true := by
  dsimp only [t96039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135018_ok,t135019_ok,t135020_ok]
  decide +kernel
def t96038 : CertTree := (.conflictDup 0 3 4 6)
theorem t96038_ok : checkTreeNode 11 72 10 [2,1,9,6,5,7,0,8,0,4] [] [] t96038 = true := by
  decide +kernel
def t96037 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t96037_ok : checkTreeNode 11 72 10 [2,1,0,6,5,7,0,8,0,4] [9] [] t96037 = true := by
  decide +kernel
def t96036 : CertTree := (.branch false t135015 [(2,t135016),(7,t135017)])
theorem t96036_ok : checkTreeNode 11 72 10 [2,1,0,6,5,7,8,0,9,4] [] [] t96036 = true := by
  dsimp only [t96036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135015_ok,t135016_ok,t135017_ok]
  decide +kernel
def t96035 : CertTree := (.branch false t135012 [(2,t135013),(8,t135014)])
theorem t96035_ok : checkTreeNode 11 72 10 [2,1,0,6,5,7,8,9,0,4] [] [] t96035 = true := by
  dsimp only [t96035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135012_ok,t135013_ok,t135014_ok]
  decide +kernel
def t96034 : CertTree := (.conflictDup 2 4 5 7)
theorem t96034_ok : checkTreeNode 11 72 10 [2,1,9,6,5,7,8,0,0,4] [] [] t96034 = true := by
  decide +kernel
def t96033 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96033_ok : checkTreeNode 11 72 10 [2,1,0,6,5,7,8,0,0,4] [9] [] t96033 = true := by
  decide +kernel
def t58711 : CertTree := (.branch false t96089 [(2,t96090),(3,t96091),(6,t96092)])
theorem t58711_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,0,7,8,4] [] [] t58711 = true := by
  dsimp only [t58711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96089_ok,t96090_ok,t96091_ok,t96092_ok]
  decide +kernel
def t58710 : CertTree := (.branch false t96085 [(2,t96086),(3,t96087),(8,t96088)])
theorem t58710_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,8,7,0,4] [] [] t58710 = true := by
  dsimp only [t58710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96085_ok,t96086_ok,t96087_ok,t96088_ok]
  decide +kernel
def t58709 : CertTree := (.branch false t96081 [(2,t96082),(6,t96083),(8,t96084)])
theorem t58709_ok : checkTreeNode 11 72 9 [2,1,0,8,5,6,0,7,0,4] [] [] t58709 = true := by
  dsimp only [t58709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96081_ok,t96082_ok,t96083_ok,t96084_ok]
  decide +kernel
def t58708 : CertTree := (.conflictDup 0 3 4 6)
theorem t58708_ok : checkTreeNode 11 72 9 [2,1,8,0,5,6,0,7,0,4] [] [] t58708 = true := by
  decide +kernel
def t58707 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t58707_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,0,7,0,4] [8] [] t58707 = true := by
  decide +kernel
def t58706 : CertTree := (.branch false t96077 [(2,t96078),(3,t96079),(7,t96080)])
theorem t58706_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,7,0,8,4] [] [] t58706 = true := by
  dsimp only [t58706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96077_ok,t96078_ok,t96079_ok,t96080_ok]
  decide +kernel
def t58705 : CertTree := (.branch false t96073 [(2,t96074),(3,t96075),(8,t96076)])
theorem t58705_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,7,8,0,4] [] [] t58705 = true := by
  dsimp only [t58705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96073_ok,t96074_ok,t96075_ok,t96076_ok]
  decide +kernel
def t58704 : CertTree := (.conflictDup 3 5 5 7)
theorem t58704_ok : checkTreeNode 11 72 9 [2,1,0,8,5,6,7,0,0,4] [] [] t58704 = true := by
  decide +kernel
def t58703 : CertTree := (.conflictDup 0 3 4 6)
theorem t58703_ok : checkTreeNode 11 72 9 [2,1,8,0,5,6,7,0,0,4] [] [] t58703 = true := by
  decide +kernel
def t58702 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t58702_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,7,0,0,4] [8] [] t58702 = true := by
  decide +kernel
def t58701 : CertTree := (.conflictDup 3 5 8 10)
theorem t58701_ok : checkTreeNode 11 72 9 [2,1,0,7,5,6,0,0,8,4] [] [] t58701 = true := by
  decide +kernel
def t58700 : CertTree := (.branch false t96069 [(2,t96070),(6,t96071),(8,t96072)])
theorem t58700_ok : checkTreeNode 11 72 9 [2,1,0,7,5,6,0,8,0,4] [] [] t58700 = true := by
  dsimp only [t58700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96069_ok,t96070_ok,t96071_ok,t96072_ok]
  decide +kernel
def t58699 : CertTree := (.branch false t96065 [(2,t96066),(7,t96067),(8,t96068)])
theorem t58699_ok : checkTreeNode 11 72 9 [2,1,0,7,5,6,8,0,0,4] [] [] t58699 = true := by
  dsimp only [t58699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96065_ok,t96066_ok,t96067_ok,t96068_ok]
  decide +kernel
def t58698 : CertTree := (.conflictDup 0 3 4 6)
theorem t58698_ok : checkTreeNode 11 72 9 [2,1,8,7,5,6,0,0,0,4] [] [] t58698 = true := by
  decide +kernel
def t58697 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t58697_ok : checkTreeNode 11 72 9 [2,1,0,7,5,6,0,0,0,4] [8] [] t58697 = true := by
  decide +kernel
def t58696 : CertTree := (.branch false t96061 [(2,t96062),(5,t96063),(6,t96064)])
theorem t58696_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,0,7,8,4] [] [] t58696 = true := by
  dsimp only [t58696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96061_ok,t96062_ok,t96063_ok,t96064_ok]
  decide +kernel
def t58695 : CertTree := (.branch false t96057 [(2,t96058),(5,t96059),(8,t96060)])
theorem t58695_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,8,7,0,4] [] [] t58695 = true := by
  dsimp only [t58695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96057_ok,t96058_ok,t96059_ok,t96060_ok]
  decide +kernel
def t58694 : CertTree := (.branch false t96053 [(2,t96054),(6,t96055),(8,t96056)])
theorem t58694_ok : checkTreeNode 11 72 9 [2,1,0,6,5,8,0,7,0,4] [] [] t58694 = true := by
  dsimp only [t58694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96053_ok,t96054_ok,t96055_ok,t96056_ok]
  decide +kernel
def t58693 : CertTree := (.conflictDup 0 3 3 5)
theorem t58693_ok : checkTreeNode 11 72 9 [2,1,8,6,5,0,0,7,0,4] [] [] t58693 = true := by
  decide +kernel
def t58692 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t58692_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,0,7,0,4] [8] [] t58692 = true := by
  decide +kernel
def t58691 : CertTree := (.branch false t96049 [(2,t96050),(5,t96051),(7,t96052)])
theorem t58691_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,7,0,8,4] [] [] t58691 = true := by
  dsimp only [t58691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96049_ok,t96050_ok,t96051_ok,t96052_ok]
  decide +kernel
def t58690 : CertTree := (.branch false t96045 [(2,t96046),(5,t96047),(8,t96048)])
theorem t58690_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,7,8,0,4] [] [] t58690 = true := by
  dsimp only [t58690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96045_ok,t96046_ok,t96047_ok,t96048_ok]
  decide +kernel
def t58689 : CertTree := (.branch false t96041 [(2,t96042),(7,t96043),(8,t96044)])
theorem t58689_ok : checkTreeNode 11 72 9 [2,1,0,6,5,8,7,0,0,4] [] [] t58689 = true := by
  dsimp only [t58689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96041_ok,t96042_ok,t96043_ok,t96044_ok]
  decide +kernel
def t58688 : CertTree := (.conflictDup 0 3 3 5)
theorem t58688_ok : checkTreeNode 11 72 9 [2,1,8,6,5,0,7,0,0,4] [] [] t58688 = true := by
  decide +kernel
def t58687 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t58687_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,7,0,0,4] [8] [] t58687 = true := by
  decide +kernel
def t58686 : CertTree := (.conflictDup 4 6 8 10)
theorem t58686_ok : checkTreeNode 11 72 9 [2,1,0,6,5,7,0,0,8,4] [] [] t58686 = true := by
  decide +kernel
def t58685 : CertTree := (.branch false t96037 [(2,t96038),(6,t96039),(8,t96040)])
theorem t58685_ok : checkTreeNode 11 72 9 [2,1,0,6,5,7,0,8,0,4] [] [] t58685 = true := by
  dsimp only [t58685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96037_ok,t96038_ok,t96039_ok,t96040_ok]
  decide +kernel
def t58684 : CertTree := (.branch false t96033 [(2,t96034),(7,t96035),(8,t96036)])
theorem t58684_ok : checkTreeNode 11 72 9 [2,1,0,6,5,7,8,0,0,4] [] [] t58684 = true := by
  dsimp only [t58684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96033_ok,t96034_ok,t96035_ok,t96036_ok]
  decide +kernel
def t58683 : CertTree := (.conflictDup 0 3 3 5)
theorem t58683_ok : checkTreeNode 11 72 9 [2,1,8,6,5,7,0,0,0,4] [] [] t58683 = true := by
  decide +kernel
def t58682 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t58682_ok : checkTreeNode 11 72 9 [2,1,0,6,5,7,0,0,0,4] [8] [] t58682 = true := by
  decide +kernel
def t29957 : CertTree := (.conflictDup 4 6 8 10)
theorem t29957_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,0,7,4] [] [] t29957 = true := by
  decide +kernel
def t29956 : CertTree := (.branch false t58707 [(2,t58708),(3,t58709),(6,t58710),(8,t58711)])
theorem t29956_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,7,0,4] [] [] t29956 = true := by
  dsimp only [t29956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58707_ok,t58708_ok,t58709_ok,t58710_ok,t58711_ok]
  decide +kernel
def t29955 : CertTree := (.branch false t58702 [(2,t58703),(3,t58704),(7,t58705),(8,t58706)])
theorem t29955_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,7,0,0,4] [] [] t29955 = true := by
  dsimp only [t29955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58702_ok,t58703_ok,t58704_ok,t58705_ok,t58706_ok]
  decide +kernel
def t29954 : CertTree := (.branch false t58697 [(2,t58698),(6,t58699),(7,t58700),(8,t58701)])
theorem t29954_ok : checkTreeNode 11 72 8 [2,1,0,7,5,6,0,0,0,4] [] [] t29954 = true := by
  dsimp only [t29954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58697_ok,t58698_ok,t58699_ok,t58700_ok,t58701_ok]
  decide +kernel
def t29953 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t29953_ok : checkTreeNode 11 72 8 [2,1,7,0,5,6,0,0,0,4] [] [] t29953 = true := by
  decide +kernel
def t29952 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t29952_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,0,0,4] [7] [] t29952 = true := by
  decide +kernel
def t29951 : CertTree := (.conflictDup 3 5 8 10)
theorem t29951_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,0,7,4] [] [] t29951 = true := by
  decide +kernel
def t29950 : CertTree := (.branch false t58692 [(2,t58693),(5,t58694),(6,t58695),(8,t58696)])
theorem t29950_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,7,0,4] [] [] t29950 = true := by
  dsimp only [t29950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58692_ok,t58693_ok,t58694_ok,t58695_ok,t58696_ok]
  decide +kernel
def t29949 : CertTree := (.branch false t58687 [(2,t58688),(5,t58689),(7,t58690),(8,t58691)])
theorem t29949_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,7,0,0,4] [] [] t29949 = true := by
  dsimp only [t29949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58687_ok,t58688_ok,t58689_ok,t58690_ok,t58691_ok]
  decide +kernel
def t29948 : CertTree := (.branch false t58682 [(2,t58683),(6,t58684),(7,t58685),(8,t58686)])
theorem t29948_ok : checkTreeNode 11 72 8 [2,1,0,6,5,7,0,0,0,4] [] [] t29948 = true := by
  dsimp only [t29948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58682_ok,t58683_ok,t58684_ok,t58685_ok,t58686_ok]
  decide +kernel
def t29947 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t29947_ok : checkTreeNode 11 72 8 [2,1,7,6,5,0,0,0,0,4] [] [] t29947 = true := by
  decide +kernel
def t29946 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t29946_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,0,0,4] [7] [] t29946 = true := by
  decide +kernel
def t12350 : CertTree := (.branch false t29952 [(2,t29953),(3,t29954),(6,t29955),(7,t29956),(8,t29957)])
theorem t12350_ok : checkTreeNode 11 72 7 [2,1,0,0,5,6,0,0,0,4] [] [] t12350 = true := by
  dsimp only [t12350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29952_ok,t29953_ok,t29954_ok,t29955_ok,t29956_ok,t29957_ok]
  decide +kernel
def t12349 : CertTree := (.branch false t29946 [(2,t29947),(5,t29948),(6,t29949),(7,t29950),(8,t29951)])
theorem t12349_ok : checkTreeNode 11 72 7 [2,1,0,6,5,0,0,0,0,4] [] [] t12349 = true := by
  dsimp only [t12349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29946_ok,t29947_ok,t29948_ok,t29949_ok,t29950_ok,t29951_ok]
  decide +kernel
end Pure11L72
