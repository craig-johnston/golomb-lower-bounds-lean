import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229682 : CertTree := (.conflictDup 2 4 6 9)
theorem t229682_ok : checkTreeNode 11 72 17 [3,5,16,1,11,14,4,6,7,2] [] [] t229682 = true := by
  decide +kernel
def t229681 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229681_ok : checkTreeNode 11 72 17 [3,5,0,1,11,14,4,6,7,2] [16] [] t229681 = true := by
  decide +kernel
def t229674 : CertTree := (.conflictDup 2 5 7 10)
theorem t229674_ok : checkTreeNode 11 72 17 [3,4,16,1,8,6,5,13,10,2] [] [] t229674 = true := by
  decide +kernel
def t229673 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229673_ok : checkTreeNode 11 72 17 [3,4,0,1,8,6,5,13,10,2] [16] [] t229673 = true := by
  decide +kernel
def t228200 : CertTree := (.branch false t229681 [(2,t229682)])
theorem t228200_ok : checkTreeNode 11 72 16 [3,5,0,1,11,14,4,6,7,2] [] [] t228200 = true := by
  dsimp only [t228200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229681_ok,t229682_ok]
  decide +kernel
def t228194 : CertTree := (.conflictDup 2 5 6 9)
theorem t228194_ok : checkTreeNode 11 72 16 [3,4,15,1,9,12,14,5,6,2] [] [] t228194 = true := by
  decide +kernel
def t228193 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228193_ok : checkTreeNode 11 72 16 [3,4,0,1,9,12,14,5,6,2] [15] [] t228193 = true := by
  decide +kernel
def t228192 : CertTree := (.branch false t229673 [(2,t229674)])
theorem t228192_ok : checkTreeNode 11 72 16 [3,4,0,1,8,6,5,13,10,2] [] [] t228192 = true := by
  dsimp only [t228192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229673_ok,t229674_ok]
  decide +kernel
def t225216 : CertTree := (.advance 7 10 t228200)
theorem t225216_ok : checkTreeNode 11 72 15 [3,5,0,1,11,14,4,6,7,2] [] [] t225216 = true := by
  dsimp only [t225216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228200_ok]
  decide +kernel
def t225215 : CertTree := (.conflictDup 2 4 7 10)
theorem t225215_ok : checkTreeNode 11 72 15 [3,5,14,1,11,0,4,6,7,2] [] [] t225215 = true := by
  decide +kernel
def t225214 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225214_ok : checkTreeNode 11 72 15 [3,5,0,1,11,0,4,6,7,2] [14] [] t225214 = true := by
  decide +kernel
def t225207 : CertTree := (.conflictDup 4 6 6 9)
theorem t225207_ok : checkTreeNode 11 72 15 [3,4,0,1,9,14,12,5,6,2] [] [] t225207 = true := by
  decide +kernel
def t225206 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t225206_ok : checkTreeNode 11 72 15 [3,4,14,1,9,0,12,5,6,2] [] [] t225206 = true := by
  decide +kernel
def t225205 : CertTree := (.dual 1 [] [])
theorem t225205_ok : checkTreeNode 11 72 15 [3,4,0,1,9,0,12,5,6,2] [14] [] t225205 = true := by
  decide +kernel
def t225204 : CertTree := (.branch false t228193 [(2,t228194)])
theorem t225204_ok : checkTreeNode 11 72 15 [3,4,0,1,9,12,14,5,6,2] [] [] t225204 = true := by
  dsimp only [t225204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228193_ok,t228194_ok]
  decide +kernel
def t225203 : CertTree := (.conflictDup 0 3 4 6)
theorem t225203_ok : checkTreeNode 11 72 15 [3,4,14,1,9,12,0,5,6,2] [] [] t225203 = true := by
  decide +kernel
def t225202 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225202_ok : checkTreeNode 11 72 15 [3,4,0,1,9,12,0,5,6,2] [14] [] t225202 = true := by
  decide +kernel
def t225201 : CertTree := (.advance 3 6 t228192)
theorem t225201_ok : checkTreeNode 11 72 15 [3,4,0,1,8,6,5,13,10,2] [] [] t225201 = true := by
  dsimp only [t225201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228192_ok]
  decide +kernel
def t218924 : CertTree := (.conflictDup 0 3 6 8)
theorem t218924_ok : checkTreeNode 11 72 14 [3,9,5,1,0,7,4,13,8,2] [] [] t218924 = true := by
  decide +kernel
def t218923 : CertTree := (.conflictDup 1 3 3 5)
theorem t218923_ok : checkTreeNode 11 72 14 [3,9,5,1,13,7,4,0,8,2] [] [] t218923 = true := by
  decide +kernel
def t218922 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218922_ok : checkTreeNode 11 72 14 [3,9,5,1,0,7,4,0,8,2] [13] [] t218922 = true := by
  decide +kernel
def t218921 : CertTree := (.branch false t225214 [(2,t225215),(5,t225216)])
theorem t218921_ok : checkTreeNode 11 72 14 [3,5,0,1,11,0,4,6,7,2] [] [] t218921 = true := by
  dsimp only [t218921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225214_ok,t225215_ok,t225216_ok]
  decide +kernel
def t218920 : CertTree := (.conflictDup 3 7 7 10)
theorem t218920_ok : checkTreeNode 11 72 14 [3,5,0,1,11,6,4,13,7,2] [] [] t218920 = true := by
  decide +kernel
def t218919 : CertTree := (.conflictDup 0 3 4 7)
theorem t218919_ok : checkTreeNode 11 72 14 [3,5,13,1,11,6,4,0,7,2] [] [] t218919 = true := by
  decide +kernel
def t218918 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218918_ok : checkTreeNode 11 72 14 [3,5,0,1,11,6,4,0,7,2] [13] [] t218918 = true := by
  decide +kernel
def t218917 : CertTree := (.conflictDup 0 4 7 9)
theorem t218917_ok : checkTreeNode 11 72 14 [3,5,11,1,0,6,4,13,7,2] [] [] t218917 = true := by
  decide +kernel
def t218916 : CertTree := (.conflictDup 0 3 4 6)
theorem t218916_ok : checkTreeNode 11 72 14 [3,5,11,1,13,6,4,0,7,2] [] [] t218916 = true := by
  decide +kernel
def t218915 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t218915_ok : checkTreeNode 11 72 14 [3,5,11,1,0,6,4,0,7,2] [13] [] t218915 = true := by
  decide +kernel
def t218888 : CertTree := (.branch false t225205 [(2,t225206),(5,t225207)])
theorem t218888_ok : checkTreeNode 11 72 14 [3,4,0,1,9,0,12,5,6,2] [] [] t218888 = true := by
  dsimp only [t218888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225205_ok,t225206_ok,t225207_ok]
  decide +kernel
def t218887 : CertTree := (.branch false t225202 [(2,t225203),(6,t225204)])
theorem t218887_ok : checkTreeNode 11 72 14 [3,4,0,1,9,12,0,5,6,2] [] [] t218887 = true := by
  dsimp only [t218887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225202_ok,t225203_ok,t225204_ok]
  decide +kernel
def t218886 : CertTree := (.conflictDup 4 6 6 9)
theorem t218886_ok : checkTreeNode 11 72 14 [3,4,0,1,8,13,6,5,10,2] [] [] t218886 = true := by
  decide +kernel
def t218885 : CertTree := (.conflictDup 1 3 7 10)
theorem t218885_ok : checkTreeNode 11 72 14 [3,4,13,1,8,0,6,5,10,2] [] [] t218885 = true := by
  decide +kernel
def t218884 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218884_ok : checkTreeNode 11 72 14 [3,4,0,1,8,0,6,5,10,2] [13] [] t218884 = true := by
  decide +kernel
def t218883 : CertTree := (.conflictDup 2 5 7 10)
theorem t218883_ok : checkTreeNode 11 72 14 [3,4,11,1,9,0,5,13,6,2] [] [] t218883 = true := by
  decide +kernel
def t218882 : CertTree := (.conflictDup 0 3 5 7)
theorem t218882_ok : checkTreeNode 11 72 14 [3,4,11,1,9,13,5,0,6,2] [] [] t218882 = true := by
  decide +kernel
def t218881 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218881_ok : checkTreeNode 11 72 14 [3,4,11,1,9,0,5,0,6,2] [13] [] t218881 = true := by
  decide +kernel
def t218880 : CertTree := (.conflictDup 5 7 7 10)
theorem t218880_ok : checkTreeNode 11 72 14 [3,4,0,1,8,13,5,6,10,2] [] [] t218880 = true := by
  decide +kernel
def t218879 : CertTree := (.conflictDup 1 4 7 10)
theorem t218879_ok : checkTreeNode 11 72 14 [3,4,13,1,8,0,5,6,10,2] [] [] t218879 = true := by
  decide +kernel
def t218878 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218878_ok : checkTreeNode 11 72 14 [3,4,0,1,8,0,5,6,10,2] [13] [] t218878 = true := by
  decide +kernel
def t218877 : CertTree := (.advance 4 6 t225201)
theorem t218877_ok : checkTreeNode 11 72 14 [3,4,0,1,8,6,5,13,10,2] [] [] t218877 = true := by
  dsimp only [t218877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225201_ok]
  decide +kernel
def t218876 : CertTree := (.conflictDup 2 4 4 6)
theorem t218876_ok : checkTreeNode 11 72 14 [3,4,13,1,8,6,5,0,10,2] [] [] t218876 = true := by
  decide +kernel
def t218875 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218875_ok : checkTreeNode 11 72 14 [3,4,0,1,8,6,5,0,10,2] [13] [] t218875 = true := by
  decide +kernel
def t205178 : CertTree := (.branch false t218922 [(4,t218923),(7,t218924)])
theorem t205178_ok : checkTreeNode 11 72 13 [3,9,5,1,0,7,4,0,8,2] [] [] t205178 = true := by
  dsimp only [t205178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218922_ok,t218923_ok,t218924_ok]
  decide +kernel
def t205177 : CertTree := (.advance 7 9 t218921)
theorem t205177_ok : checkTreeNode 11 72 13 [3,5,0,1,11,0,4,6,7,2] [] [] t205177 = true := by
  dsimp only [t205177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218921_ok]
  decide +kernel
def t205176 : CertTree := (.conflictDup 4 6 7 9)
theorem t205176_ok : checkTreeNode 11 72 13 [3,5,0,1,12,6,4,11,7,2] [] [] t205176 = true := by
  decide +kernel
def t205175 : CertTree := (.conflictDup 0 3 7 10)
theorem t205175_ok : checkTreeNode 11 72 13 [3,5,12,1,0,6,4,11,7,2] [] [] t205175 = true := by
  decide +kernel
def t205174 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t205174_ok : checkTreeNode 11 72 13 [3,5,0,1,0,6,4,11,7,2] [12] [] t205174 = true := by
  decide +kernel
def t205173 : CertTree := (.branch false t218918 [(2,t218919),(7,t218920)])
theorem t205173_ok : checkTreeNode 11 72 13 [3,5,0,1,11,6,4,0,7,2] [] [] t205173 = true := by
  dsimp only [t205173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218918_ok,t218919_ok,t218920_ok]
  decide +kernel
def t205172 : CertTree := (.branch false t218915 [(4,t218916),(7,t218917)])
theorem t205172_ok : checkTreeNode 11 72 13 [3,5,11,1,0,6,4,0,7,2] [] [] t205172 = true := by
  dsimp only [t205172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218915_ok,t218916_ok,t218917_ok]
  decide +kernel
def t205171 : CertTree := (.conflictDup 3 6 7 9)
theorem t205171_ok : checkTreeNode 11 72 13 [3,5,0,1,6,12,4,10,9,2] [] [] t205171 = true := by
  decide +kernel
def t205170 : CertTree := (.conflictDup 0 4 7 10)
theorem t205170_ok : checkTreeNode 11 72 13 [3,5,12,1,6,0,4,10,9,2] [] [] t205170 = true := by
  decide +kernel
def t205169 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205169_ok : checkTreeNode 11 72 13 [3,5,0,1,6,0,4,10,9,2] [12] [] t205169 = true := by
  decide +kernel
def t205168 : CertTree := (.conflictDup 3 7 7 9)
theorem t205168_ok : checkTreeNode 11 72 13 [3,5,0,1,6,10,4,12,9,2] [] [] t205168 = true := by
  decide +kernel
def t205167 : CertTree := (.conflictDup 0 3 4 7)
theorem t205167_ok : checkTreeNode 11 72 13 [3,5,12,1,6,10,4,0,9,2] [] [] t205167 = true := by
  decide +kernel
def t205166 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205166_ok : checkTreeNode 11 72 13 [3,5,0,1,6,10,4,0,9,2] [12] [] t205166 = true := by
  decide +kernel
def t205105 : CertTree := (.conflictDup 3 5 7 10)
theorem t205105_ok : checkTreeNode 11 72 13 [3,4,0,1,12,10,9,5,6,2] [] [] t205105 = true := by
  decide +kernel
def t205104 : CertTree := (.conflictDup 2 4 7 10)
theorem t205104_ok : checkTreeNode 11 72 13 [3,4,12,1,0,10,9,5,6,2] [] [] t205104 = true := by
  decide +kernel
def t205103 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t205103_ok : checkTreeNode 11 72 13 [3,4,0,1,0,10,9,5,6,2] [12] [] t205103 = true := by
  decide +kernel
def t205102 : CertTree := (.conflictDup 3 5 7 10)
theorem t205102_ok : checkTreeNode 11 72 13 [3,4,0,1,12,9,10,5,6,2] [] [] t205102 = true := by
  decide +kernel
def t205101 : CertTree := (.conflictDup 2 4 7 10)
theorem t205101_ok : checkTreeNode 11 72 13 [3,4,12,1,0,9,10,5,6,2] [] [] t205101 = true := by
  decide +kernel
def t205100 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t205100_ok : checkTreeNode 11 72 13 [3,4,0,1,0,9,10,5,6,2] [12] [] t205100 = true := by
  decide +kernel
def t205099 : CertTree := (.advance 7 10 t218888)
theorem t205099_ok : checkTreeNode 11 72 13 [3,4,0,1,9,0,12,5,6,2] [] [] t205099 = true := by
  dsimp only [t205099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218888_ok]
  decide +kernel
def t205098 : CertTree := (.advance 7 10 t218887)
theorem t205098_ok : checkTreeNode 11 72 13 [3,4,0,1,9,12,0,5,6,2] [] [] t205098 = true := by
  dsimp only [t205098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218887_ok]
  decide +kernel
def t205097 : CertTree := (.conflictDup 2 4 7 10)
theorem t205097_ok : checkTreeNode 11 72 13 [3,4,12,1,9,0,0,5,6,2] [] [] t205097 = true := by
  decide +kernel
def t205096 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t205096_ok : checkTreeNode 11 72 13 [3,4,0,1,9,0,0,5,6,2] [12] [] t205096 = true := by
  decide +kernel
def t205095 : CertTree := (.branch false t218884 [(2,t218885),(5,t218886)])
theorem t205095_ok : checkTreeNode 11 72 13 [3,4,0,1,8,0,6,5,10,2] [] [] t205095 = true := by
  dsimp only [t205095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218884_ok,t218885_ok,t218886_ok]
  decide +kernel
def t205094 : CertTree := (.conflictDup 3 6 7 10)
theorem t205094_ok : checkTreeNode 11 72 13 [3,4,0,1,8,10,6,5,12,2] [] [] t205094 = true := by
  decide +kernel
def t205093 : CertTree := (.conflictDup 2 5 5 8)
theorem t205093_ok : checkTreeNode 11 72 13 [3,4,12,1,8,10,6,5,0,2] [] [] t205093 = true := by
  decide +kernel
def t205092 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t205092_ok : checkTreeNode 11 72 13 [3,4,0,1,8,10,6,5,0,2] [12] [] t205092 = true := by
  decide +kernel
def t205091 : CertTree := (.conflictDup 5 7 7 10)
theorem t205091_ok : checkTreeNode 11 72 13 [3,4,0,1,10,12,5,9,6,2] [] [] t205091 = true := by
  decide +kernel
def t205090 : CertTree := (.conflictDup 1 4 7 10)
theorem t205090_ok : checkTreeNode 11 72 13 [3,4,12,1,10,0,5,9,6,2] [] [] t205090 = true := by
  decide +kernel
def t205089 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205089_ok : checkTreeNode 11 72 13 [3,4,0,1,10,0,5,9,6,2] [12] [] t205089 = true := by
  decide +kernel
def t205088 : CertTree := (.conflictDup 3 6 7 10)
theorem t205088_ok : checkTreeNode 11 72 13 [3,4,0,1,10,9,5,12,6,2] [] [] t205088 = true := by
  decide +kernel
def t205087 : CertTree := (.conflictDup 0 3 4 6)
theorem t205087_ok : checkTreeNode 11 72 13 [3,4,12,1,10,9,5,0,6,2] [] [] t205087 = true := by
  decide +kernel
def t205086 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t205086_ok : checkTreeNode 11 72 13 [3,4,0,1,10,9,5,0,6,2] [12] [] t205086 = true := by
  decide +kernel
def t205085 : CertTree := (.conflictDup 5 7 7 9)
theorem t205085_ok : checkTreeNode 11 72 13 [3,4,0,1,9,12,5,11,6,2] [] [] t205085 = true := by
  decide +kernel
def t205084 : CertTree := (.conflictDup 0 3 7 10)
theorem t205084_ok : checkTreeNode 11 72 13 [3,4,12,1,9,0,5,11,6,2] [] [] t205084 = true := by
  decide +kernel
def t205083 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205083_ok : checkTreeNode 11 72 13 [3,4,0,1,9,0,5,11,6,2] [12] [] t205083 = true := by
  decide +kernel
def t205082 : CertTree := (.conflictDup 4 6 7 10)
theorem t205082_ok : checkTreeNode 11 72 13 [3,4,0,1,9,11,5,12,6,2] [] [] t205082 = true := by
  decide +kernel
def t205081 : CertTree := (.conflictDup 1 3 5 7)
theorem t205081_ok : checkTreeNode 11 72 13 [3,4,12,1,9,11,5,0,6,2] [] [] t205081 = true := by
  decide +kernel
def t205080 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t205080_ok : checkTreeNode 11 72 13 [3,4,0,1,9,11,5,0,6,2] [12] [] t205080 = true := by
  decide +kernel
def t205079 : CertTree := (.branch false t218881 [(5,t218882),(7,t218883)])
theorem t205079_ok : checkTreeNode 11 72 13 [3,4,11,1,9,0,5,0,6,2] [] [] t205079 = true := by
  dsimp only [t205079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218881_ok,t218882_ok,t218883_ok]
  decide +kernel
def t205078 : CertTree := (.branch false t218878 [(2,t218879),(5,t218880)])
theorem t205078_ok : checkTreeNode 11 72 13 [3,4,0,1,8,0,5,6,10,2] [] [] t205078 = true := by
  dsimp only [t205078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218878_ok,t218879_ok,t218880_ok]
  decide +kernel
def t205077 : CertTree := (.conflictDup 4 6 7 9)
theorem t205077_ok : checkTreeNode 11 72 13 [3,4,0,1,8,10,5,6,12,2] [] [] t205077 = true := by
  decide +kernel
def t205076 : CertTree := (.conflictDup 2 5 5 8)
theorem t205076_ok : checkTreeNode 11 72 13 [3,4,12,1,8,10,5,6,0,2] [] [] t205076 = true := by
  decide +kernel
def t205075 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t205075_ok : checkTreeNode 11 72 13 [3,4,0,1,8,10,5,6,0,2] [12] [] t205075 = true := by
  decide +kernel
def t205074 : CertTree := (.conflictDup 3 6 7 10)
theorem t205074_ok : checkTreeNode 11 72 13 [3,4,0,1,12,6,5,9,8,2] [] [] t205074 = true := by
  decide +kernel
def t205073 : CertTree := (.conflictDup 0 3 7 10)
theorem t205073_ok : checkTreeNode 11 72 13 [3,4,12,1,0,6,5,9,8,2] [] [] t205073 = true := by
  decide +kernel
def t205072 : CertTree := (.dual 10004 [(78,p 0x26494834618828c2),(310,p 0x1e31482c418820c2),(930,p 0x1a31482c418820c2),(232,p 0x34629020c6),(698,p 0x162948)] [])
theorem t205072_ok : checkTreeNode 11 72 13 [3,4,0,1,0,6,5,9,8,2] [12] [] t205072 = true := by
  decide +kernel
def t205071 : CertTree := (.branch false t218875 [(2,t218876),(7,t218877)])
theorem t205071_ok : checkTreeNode 11 72 13 [3,4,0,1,8,6,5,0,10,2] [] [] t205071 = true := by
  dsimp only [t205071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218875_ok,t218876_ok,t218877_ok]
  decide +kernel
def t180127 : CertTree := (.conflictDup 0 3 7 9)
theorem t180127_ok : checkTreeNode 11 72 12 [3,10,5,1,0,8,4,11,7,2] [] [] t180127 = true := by
  decide +kernel
def t180126 : CertTree := (.conflictDup 3 5 5 7)
theorem t180126_ok : checkTreeNode 11 72 12 [3,10,5,1,11,8,4,0,7,2] [] [] t180126 = true := by
  decide +kernel
def t180125 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180125_ok : checkTreeNode 11 72 12 [3,10,5,1,0,8,4,0,7,2] [11] [] t180125 = true := by
  decide +kernel
def t180124 : CertTree := (.advance 0 2 t205178)
theorem t180124_ok : checkTreeNode 11 72 12 [3,9,5,1,0,7,4,0,8,2] [] [] t180124 = true := by
  dsimp only [t180124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205178_ok]
  decide +kernel
def t180123 : CertTree := (.conflictDup 5 7 7 10)
theorem t180123_ok : checkTreeNode 11 72 12 [3,5,0,1,0,11,4,6,7,2] [] [] t180123 = true := by
  decide +kernel
def t180122 : CertTree := (.advance 3 5 t205177)
theorem t180122_ok : checkTreeNode 11 72 12 [3,5,0,1,11,0,4,6,7,2] [] [] t180122 = true := by
  dsimp only [t180122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205177_ok]
  decide +kernel
def t180121 : CertTree := (.conflictDup 0 3 6 10)
theorem t180121_ok : checkTreeNode 11 72 12 [3,5,11,1,0,0,4,6,7,2] [] [] t180121 = true := by
  decide +kernel
def t180120 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t180120_ok : checkTreeNode 11 72 12 [3,5,0,1,0,0,4,6,7,2] [11] [] t180120 = true := by
  decide +kernel
def t180119 : CertTree := (.branch false t205174 [(2,t205175),(4,t205176)])
theorem t180119_ok : checkTreeNode 11 72 12 [3,5,0,1,0,6,4,11,7,2] [] [] t180119 = true := by
  dsimp only [t180119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205174_ok,t205175_ok,t205176_ok]
  decide +kernel
def t180118 : CertTree := (.advance 3 5 t205173)
theorem t180118_ok : checkTreeNode 11 72 12 [3,5,0,1,11,6,4,0,7,2] [] [] t180118 = true := by
  dsimp only [t180118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205173_ok]
  decide +kernel
def t180117 : CertTree := (.advance 2 4 t205172)
theorem t180117_ok : checkTreeNode 11 72 12 [3,5,11,1,0,6,4,0,7,2] [] [] t180117 = true := by
  dsimp only [t180117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205172_ok]
  decide +kernel
def t180116 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180116_ok : checkTreeNode 11 72 12 [3,5,0,1,0,6,4,0,7,2] [11] [] t180116 = true := by
  decide +kernel
def t180115 : CertTree := (.branch false t205169 [(2,t205170),(5,t205171)])
theorem t180115_ok : checkTreeNode 11 72 12 [3,5,0,1,6,0,4,10,9,2] [] [] t180115 = true := by
  dsimp only [t180115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205169_ok,t205170_ok,t205171_ok]
  decide +kernel
def t180114 : CertTree := (.branch false t205166 [(2,t205167),(7,t205168)])
theorem t180114_ok : checkTreeNode 11 72 12 [3,5,0,1,6,10,4,0,9,2] [] [] t180114 = true := by
  dsimp only [t180114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205166_ok,t205167_ok,t205168_ok]
  decide +kernel
def t180113 : CertTree := (.conflictDup 4 7 7 10)
theorem t180113_ok : checkTreeNode 11 72 12 [3,5,0,1,6,11,4,9,10,2] [] [] t180113 = true := by
  decide +kernel
def t180112 : CertTree := (.conflictDup 2 4 8 10)
theorem t180112_ok : checkTreeNode 11 72 12 [3,5,11,1,6,0,4,9,10,2] [] [] t180112 = true := by
  decide +kernel
def t180111 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180111_ok : checkTreeNode 11 72 12 [3,5,0,1,6,0,4,9,10,2] [11] [] t180111 = true := by
  decide +kernel
def t180110 : CertTree := (.conflictDup 6 8 8 10)
theorem t180110_ok : checkTreeNode 11 72 12 [3,5,0,1,6,10,4,9,11,2] [] [] t180110 = true := by
  decide +kernel
def t180109 : CertTree := (.conflictDup 1 5 5 8)
theorem t180109_ok : checkTreeNode 11 72 12 [3,5,11,1,6,10,4,9,0,2] [] [] t180109 = true := by
  decide +kernel
def t180108 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180108_ok : checkTreeNode 11 72 12 [3,5,0,1,6,10,4,9,0,2] [11] [] t180108 = true := by
  decide +kernel
def t180107 : CertTree := (.conflictDup 4 6 6 8)
theorem t180107_ok : checkTreeNode 11 72 12 [3,5,0,1,6,9,4,11,10,2] [] [] t180107 = true := by
  decide +kernel
def t180106 : CertTree := (.conflictDup 2 4 8 10)
theorem t180106_ok : checkTreeNode 11 72 12 [3,5,11,1,6,9,4,0,10,2] [] [] t180106 = true := by
  decide +kernel
def t180105 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180105_ok : checkTreeNode 11 72 12 [3,5,0,1,6,9,4,0,10,2] [11] [] t180105 = true := by
  decide +kernel
def t180104 : CertTree := (.conflictDup 5 7 8 10)
theorem t180104_ok : checkTreeNode 11 72 12 [3,5,0,1,6,9,4,10,11,2] [] [] t180104 = true := by
  decide +kernel
def t180103 : CertTree := (.conflictDup 1 5 5 8)
theorem t180103_ok : checkTreeNode 11 72 12 [3,5,11,1,6,9,4,10,0,2] [] [] t180103 = true := by
  decide +kernel
def t180102 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t180102_ok : checkTreeNode 11 72 12 [3,5,0,1,6,9,4,10,0,2] [11] [] t180102 = true := by
  decide +kernel
def t180001 : CertTree := (.branch false t205103 [(2,t205104),(4,t205105)])
theorem t180001_ok : checkTreeNode 11 72 12 [3,4,0,1,0,10,9,5,6,2] [] [] t180001 = true := by
  dsimp only [t180001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205103_ok,t205104_ok,t205105_ok]
  decide +kernel
def t180000 : CertTree := (.branch false t205100 [(2,t205101),(4,t205102)])
theorem t180000_ok : checkTreeNode 11 72 12 [3,4,0,1,0,9,10,5,6,2] [] [] t180000 = true := by
  dsimp only [t180000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205100_ok,t205101_ok,t205102_ok]
  decide +kernel
def t179999 : CertTree := (.branch false t205096 [(2,t205097),(5,t205098),(6,t205099)])
theorem t179999_ok : checkTreeNode 11 72 12 [3,4,0,1,9,0,0,5,6,2] [] [] t179999 = true := by
  dsimp only [t179999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205096_ok,t205097_ok,t205098_ok,t205099_ok]
  decide +kernel
def t179998 : CertTree := (.advance 8 10 t205095)
theorem t179998_ok : checkTreeNode 11 72 12 [3,4,0,1,8,0,6,5,10,2] [] [] t179998 = true := by
  dsimp only [t179998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205095_ok]
  decide +kernel
def t179997 : CertTree := (.branch false t205092 [(2,t205093),(8,t205094)])
theorem t179997_ok : checkTreeNode 11 72 12 [3,4,0,1,8,10,6,5,0,2] [] [] t179997 = true := by
  dsimp only [t179997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205092_ok,t205093_ok,t205094_ok]
  decide +kernel
def t179996 : CertTree := (.conflictDup 6 8 8 10)
theorem t179996_ok : checkTreeNode 11 72 12 [3,4,0,1,9,6,8,5,11,2] [] [] t179996 = true := by
  decide +kernel
def t179995 : CertTree := (.conflictDup 0 4 5 8)
theorem t179995_ok : checkTreeNode 11 72 12 [3,4,11,1,9,6,8,5,0,2] [] [] t179995 = true := by
  decide +kernel
def t179994 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179994_ok : checkTreeNode 11 72 12 [3,4,0,1,9,6,8,5,0,2] [11] [] t179994 = true := by
  decide +kernel
def t179993 : CertTree := (.branch false t205089 [(2,t205090),(5,t205091)])
theorem t179993_ok : checkTreeNode 11 72 12 [3,4,0,1,10,0,5,9,6,2] [] [] t179993 = true := by
  dsimp only [t179993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205089_ok,t205090_ok,t205091_ok]
  decide +kernel
def t179992 : CertTree := (.conflictDup 3 6 6 9)
theorem t179992_ok : checkTreeNode 11 72 12 [3,4,0,1,11,9,5,10,6,2] [] [] t179992 = true := by
  decide +kernel
def t179991 : CertTree := (.conflictDup 0 3 7 10)
theorem t179991_ok : checkTreeNode 11 72 12 [3,4,11,1,0,9,5,10,6,2] [] [] t179991 = true := by
  decide +kernel
def t179990 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179990_ok : checkTreeNode 11 72 12 [3,4,0,1,0,9,5,10,6,2] [11] [] t179990 = true := by
  decide +kernel
def t179989 : CertTree := (.branch false t205086 [(2,t205087),(7,t205088)])
theorem t179989_ok : checkTreeNode 11 72 12 [3,4,0,1,10,9,5,0,6,2] [] [] t179989 = true := by
  dsimp only [t179989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205086_ok,t205087_ok,t205088_ok]
  decide +kernel
def t179988 : CertTree := (.branch false t205083 [(2,t205084),(5,t205085)])
theorem t179988_ok : checkTreeNode 11 72 12 [3,4,0,1,9,0,5,11,6,2] [] [] t179988 = true := by
  dsimp only [t179988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205083_ok,t205084_ok,t205085_ok]
  decide +kernel
def t179987 : CertTree := (.branch false t205080 [(2,t205081),(7,t205082)])
theorem t179987_ok : checkTreeNode 11 72 12 [3,4,0,1,9,11,5,0,6,2] [] [] t179987 = true := by
  dsimp only [t179987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205080_ok,t205081_ok,t205082_ok]
  decide +kernel
def t179986 : CertTree := (.advance 2 4 t205079)
theorem t179986_ok : checkTreeNode 11 72 12 [3,4,11,1,9,0,5,0,6,2] [] [] t179986 = true := by
  dsimp only [t179986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205079_ok]
  decide +kernel
def t179985 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t179985_ok : checkTreeNode 11 72 12 [3,4,0,1,9,0,5,0,6,2] [11] [] t179985 = true := by
  decide +kernel
def t179984 : CertTree := (.advance 8 10 t205078)
theorem t179984_ok : checkTreeNode 11 72 12 [3,4,0,1,8,0,5,6,10,2] [] [] t179984 = true := by
  dsimp only [t179984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205078_ok]
  decide +kernel
def t179983 : CertTree := (.branch false t205075 [(2,t205076),(8,t205077)])
theorem t179983_ok : checkTreeNode 11 72 12 [3,4,0,1,8,10,5,6,0,2] [] [] t179983 = true := by
  dsimp only [t179983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205075_ok,t205076_ok,t205077_ok]
  decide +kernel
def t179982 : CertTree := (.branch false t205072 [(2,t205073),(4,t205074)])
theorem t179982_ok : checkTreeNode 11 72 12 [3,4,0,1,0,6,5,9,8,2] [] [] t179982 = true := by
  dsimp only [t179982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205072_ok,t205073_ok,t205074_ok]
  decide +kernel
def t179981 : CertTree := (.advance 8 10 t205071)
theorem t179981_ok : checkTreeNode 11 72 12 [3,4,0,1,8,6,5,0,10,2] [] [] t179981 = true := by
  dsimp only [t179981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205071_ok]
  decide +kernel
def t146428 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t146428_ok : checkTreeNode 11 72 11 [3,0,5,1,0,8,4,10,7,2] [] [] t146428 = true := by
  decide +kernel
def t146427 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146427_ok : checkTreeNode 11 72 11 [3,0,5,1,10,8,4,0,7,2] [] [] t146427 = true := by
  decide +kernel
def t146426 : CertTree := (.branch false t180125 [(4,t180126),(7,t180127)])
theorem t146426_ok : checkTreeNode 11 72 11 [3,10,5,1,0,8,4,0,7,2] [] [] t146426 = true := by
  dsimp only [t146426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180125_ok,t180126_ok,t180127_ok]
  decide +kernel
def t146425 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146425_ok : checkTreeNode 11 72 11 [3,0,5,1,0,8,4,0,7,2] [10] [] t146425 = true := by
  decide +kernel
def t146424 : CertTree := (.advance 5 7 t180124)
theorem t146424_ok : checkTreeNode 11 72 11 [3,9,5,1,0,7,4,0,8,2] [] [] t146424 = true := by
  dsimp only [t146424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180124_ok]
  decide +kernel
def t146423 : CertTree := (.branch false t180120 [(2,t180121),(4,t180122),(5,t180123)])
theorem t146423_ok : checkTreeNode 11 72 11 [3,5,0,1,0,0,4,6,7,2] [] [] t146423 = true := by
  dsimp only [t146423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180120_ok,t180121_ok,t180122_ok,t180123_ok]
  decide +kernel
def t146422 : CertTree := (.branch false t180116 [(2,t180117),(4,t180118),(7,t180119)])
theorem t146422_ok : checkTreeNode 11 72 11 [3,5,0,1,0,6,4,0,7,2] [] [] t146422 = true := by
  dsimp only [t146422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180116_ok,t180117_ok,t180118_ok,t180119_ok]
  decide +kernel
def t146421 : CertTree := (.advance 8 10 t180115)
theorem t146421_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,4,10,9,2] [] [] t146421 = true := by
  dsimp only [t146421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180115_ok]
  decide +kernel
def t146420 : CertTree := (.advance 8 10 t180114)
theorem t146420_ok : checkTreeNode 11 72 11 [3,5,0,1,6,10,4,0,9,2] [] [] t146420 = true := by
  dsimp only [t146420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180114_ok]
  decide +kernel
def t146419 : CertTree := (.conflictDup 2 4 8 10)
theorem t146419_ok : checkTreeNode 11 72 11 [3,5,10,1,6,0,4,0,9,2] [] [] t146419 = true := by
  decide +kernel
def t146418 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146418_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,4,0,9,2] [10] [] t146418 = true := by
  decide +kernel
def t146417 : CertTree := (.branch false t180111 [(2,t180112),(5,t180113)])
theorem t146417_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,4,9,10,2] [] [] t146417 = true := by
  dsimp only [t146417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180111_ok,t180112_ok,t180113_ok]
  decide +kernel
def t146416 : CertTree := (.branch false t180108 [(2,t180109),(8,t180110)])
theorem t146416_ok : checkTreeNode 11 72 11 [3,5,0,1,6,10,4,9,0,2] [] [] t146416 = true := by
  dsimp only [t146416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180108_ok,t180109_ok,t180110_ok]
  decide +kernel
def t146415 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t146415_ok : checkTreeNode 11 72 11 [3,5,10,1,6,0,4,9,0,2] [] [] t146415 = true := by
  decide +kernel
def t146414 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t146414_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,4,9,0,2] [10] [] t146414 = true := by
  decide +kernel
def t146413 : CertTree := (.branch false t180105 [(2,t180106),(7,t180107)])
theorem t146413_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,4,0,10,2] [] [] t146413 = true := by
  dsimp only [t146413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180105_ok,t180106_ok,t180107_ok]
  decide +kernel
def t146412 : CertTree := (.branch false t180102 [(2,t180103),(8,t180104)])
theorem t146412_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,4,10,0,2] [] [] t146412 = true := by
  dsimp only [t146412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180102_ok,t180103_ok,t180104_ok]
  decide +kernel
def t146411 : CertTree := (.conflictDup 0 4 4 7)
theorem t146411_ok : checkTreeNode 11 72 11 [3,5,10,1,6,9,4,0,0,2] [] [] t146411 = true := by
  decide +kernel
def t146410 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t146410_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,4,0,0,2] [10] [] t146410 = true := by
  decide +kernel
def t146291 : CertTree := (.advance 7 9 t180001)
theorem t146291_ok : checkTreeNode 11 72 11 [3,4,0,1,0,10,9,5,6,2] [] [] t146291 = true := by
  dsimp only [t146291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180001_ok]
  decide +kernel
def t146290 : CertTree := (.conflictDup 3 5 7 9)
theorem t146290_ok : checkTreeNode 11 72 11 [3,4,0,1,10,0,9,5,6,2] [] [] t146290 = true := by
  decide +kernel
def t146289 : CertTree := (.conflictDup 2 4 7 9)
theorem t146289_ok : checkTreeNode 11 72 11 [3,4,10,1,0,0,9,5,6,2] [] [] t146289 = true := by
  decide +kernel
def t146288 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146288_ok : checkTreeNode 11 72 11 [3,4,0,1,0,0,9,5,6,2] [10] [] t146288 = true := by
  decide +kernel
def t146287 : CertTree := (.advance 7 9 t180000)
theorem t146287_ok : checkTreeNode 11 72 11 [3,4,0,1,0,9,10,5,6,2] [] [] t146287 = true := by
  dsimp only [t146287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180000_ok]
  decide +kernel
def t146286 : CertTree := (.conflictDup 3 5 7 9)
theorem t146286_ok : checkTreeNode 11 72 11 [3,4,0,1,10,9,0,5,6,2] [] [] t146286 = true := by
  decide +kernel
def t146285 : CertTree := (.conflictDup 2 4 7 9)
theorem t146285_ok : checkTreeNode 11 72 11 [3,4,10,1,0,9,0,5,6,2] [] [] t146285 = true := by
  decide +kernel
def t146284 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146284_ok : checkTreeNode 11 72 11 [3,4,0,1,0,9,0,5,6,2] [10] [] t146284 = true := by
  decide +kernel
def t146283 : CertTree := (.advance 7 9 t179999)
theorem t146283_ok : checkTreeNode 11 72 11 [3,4,0,1,9,0,0,5,6,2] [] [] t146283 = true := by
  dsimp only [t146283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179999_ok]
  decide +kernel
def t146282 : CertTree := (.advance 6 8 t179998)
theorem t146282_ok : checkTreeNode 11 72 11 [3,4,0,1,8,0,6,5,10,2] [] [] t146282 = true := by
  dsimp only [t146282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179998_ok]
  decide +kernel
def t146281 : CertTree := (.advance 6 8 t179997)
theorem t146281_ok : checkTreeNode 11 72 11 [3,4,0,1,8,10,6,5,0,2] [] [] t146281 = true := by
  dsimp only [t146281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179997_ok]
  decide +kernel
def t146280 : CertTree := (.conflictDup 2 4 6 8)
theorem t146280_ok : checkTreeNode 11 72 11 [3,4,10,1,8,0,6,5,0,2] [] [] t146280 = true := by
  decide +kernel
def t146279 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146279_ok : checkTreeNode 11 72 11 [3,4,0,1,8,0,6,5,0,2] [10] [] t146279 = true := by
  decide +kernel
def t146278 : CertTree := (.branch false t179994 [(2,t179995),(8,t179996)])
theorem t146278_ok : checkTreeNode 11 72 11 [3,4,0,1,9,6,8,5,0,2] [] [] t146278 = true := by
  dsimp only [t146278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179994_ok,t179995_ok,t179996_ok]
  decide +kernel
def t146277 : CertTree := (.conflictDup 3 6 7 9)
theorem t146277_ok : checkTreeNode 11 72 11 [3,4,0,1,8,6,0,5,10,2] [] [] t146277 = true := by
  decide +kernel
def t146276 : CertTree := (.conflictDup 3 6 6 8)
theorem t146276_ok : checkTreeNode 11 72 11 [3,4,0,1,8,6,10,5,0,2] [] [] t146276 = true := by
  decide +kernel
def t146275 : CertTree := (.conflictDup 1 3 4 6)
theorem t146275_ok : checkTreeNode 11 72 11 [3,4,10,1,8,6,0,5,0,2] [] [] t146275 = true := by
  decide +kernel
def t146274 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t146274_ok : checkTreeNode 11 72 11 [3,4,0,1,8,6,0,5,0,2] [10] [] t146274 = true := by
  decide +kernel
def t146273 : CertTree := (.conflictDup 5 7 7 9)
theorem t146273_ok : checkTreeNode 11 72 11 [3,4,0,1,0,10,5,9,6,2] [] [] t146273 = true := by
  decide +kernel
def t146272 : CertTree := (.advance 3 5 t179993)
theorem t146272_ok : checkTreeNode 11 72 11 [3,4,0,1,10,0,5,9,6,2] [] [] t146272 = true := by
  dsimp only [t146272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179993_ok]
  decide +kernel
def t146271 : CertTree := (.conflictDup 0 3 7 10)
theorem t146271_ok : checkTreeNode 11 72 11 [3,4,10,1,0,0,5,9,6,2] [] [] t146271 = true := by
  decide +kernel
def t146270 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t146270_ok : checkTreeNode 11 72 11 [3,4,0,1,0,0,5,9,6,2] [10] [] t146270 = true := by
  decide +kernel
def t146269 : CertTree := (.branch false t179990 [(2,t179991),(4,t179992)])
theorem t146269_ok : checkTreeNode 11 72 11 [3,4,0,1,0,9,5,10,6,2] [] [] t146269 = true := by
  dsimp only [t146269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179990_ok,t179991_ok,t179992_ok]
  decide +kernel
def t146268 : CertTree := (.advance 3 5 t179989)
theorem t146268_ok : checkTreeNode 11 72 11 [3,4,0,1,10,9,5,0,6,2] [] [] t146268 = true := by
  dsimp only [t146268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179989_ok]
  decide +kernel
def t146267 : CertTree := (.conflictDup 1 3 5 7)
theorem t146267_ok : checkTreeNode 11 72 11 [3,4,10,1,0,9,5,0,6,2] [] [] t146267 = true := by
  decide +kernel
def t146266 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t146266_ok : checkTreeNode 11 72 11 [3,4,0,1,0,9,5,0,6,2] [10] [] t146266 = true := by
  decide +kernel
def t146265 : CertTree := (.branch false t179985 [(2,t179986),(5,t179987),(7,t179988)])
theorem t146265_ok : checkTreeNode 11 72 11 [3,4,0,1,9,0,5,0,6,2] [] [] t146265 = true := by
  dsimp only [t146265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179985_ok,t179986_ok,t179987_ok,t179988_ok]
  decide +kernel
def t146264 : CertTree := (.advance 6 8 t179984)
theorem t146264_ok : checkTreeNode 11 72 11 [3,4,0,1,8,0,5,6,10,2] [] [] t146264 = true := by
  dsimp only [t146264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179984_ok]
  decide +kernel
def t146263 : CertTree := (.advance 6 8 t179983)
theorem t146263_ok : checkTreeNode 11 72 11 [3,4,0,1,8,10,5,6,0,2] [] [] t146263 = true := by
  dsimp only [t146263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179983_ok]
  decide +kernel
def t146262 : CertTree := (.conflictDup 2 4 6 8)
theorem t146262_ok : checkTreeNode 11 72 11 [3,4,10,1,8,0,5,6,0,2] [] [] t146262 = true := by
  decide +kernel
def t146261 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146261_ok : checkTreeNode 11 72 11 [3,4,0,1,8,0,5,6,0,2] [10] [] t146261 = true := by
  decide +kernel
def t146260 : CertTree := (.advance 5 7 t179982)
theorem t146260_ok : checkTreeNode 11 72 11 [3,4,0,1,0,6,5,9,8,2] [] [] t146260 = true := by
  dsimp only [t146260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179982_ok]
  decide +kernel
def t146259 : CertTree := (.advance 5 7 t179981)
theorem t146259_ok : checkTreeNode 11 72 11 [3,4,0,1,8,6,5,0,10,2] [] [] t146259 = true := by
  dsimp only [t146259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179981_ok]
  decide +kernel
def t146258 : CertTree := (.conflictDup 3 6 6 8)
theorem t146258_ok : checkTreeNode 11 72 11 [3,4,0,1,8,6,5,10,0,2] [] [] t146258 = true := by
  decide +kernel
def t146257 : CertTree := (.conflictDup 2 4 5 7)
theorem t146257_ok : checkTreeNode 11 72 11 [3,4,10,1,8,6,5,0,0,2] [] [] t146257 = true := by
  decide +kernel
def t146256 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t146256_ok : checkTreeNode 11 72 11 [3,4,0,1,8,6,5,0,0,2] [10] [] t146256 = true := by
  decide +kernel
def t107267 : CertTree := (.branch false t146425 [(1,t146426),(4,t146427),(7,t146428)])
theorem t107267_ok : checkTreeNode 11 72 10 [3,0,5,1,0,8,4,0,7,2] [] [] t107267 = true := by
  dsimp only [t107267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146425_ok,t146426_ok,t146427_ok,t146428_ok]
  decide +kernel
def t107266 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t107266_ok : checkTreeNode 11 72 10 [3,0,5,1,0,7,4,9,8,2] [] [] t107266 = true := by
  decide +kernel
def t107265 : CertTree := (.conflictDup 3 5 8 10)
theorem t107265_ok : checkTreeNode 11 72 10 [3,0,5,1,9,7,4,0,8,2] [] [] t107265 = true := by
  decide +kernel
def t107264 : CertTree := (.advance 8 10 t146424)
theorem t107264_ok : checkTreeNode 11 72 10 [3,9,5,1,0,7,4,0,8,2] [] [] t107264 = true := by
  dsimp only [t107264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146424_ok]
  decide +kernel
def t107263 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t107263_ok : checkTreeNode 11 72 10 [3,0,5,1,0,7,4,0,8,2] [9] [] t107263 = true := by
  decide +kernel
def t107262 : CertTree := (.advance 6 8 t146423)
theorem t107262_ok : checkTreeNode 11 72 10 [3,5,0,1,0,0,4,6,7,2] [] [] t107262 = true := by
  dsimp only [t107262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146423_ok]
  decide +kernel
def t107261 : CertTree := (.conflictDup 5 7 8 10)
theorem t107261_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,4,6,9,2] [] [] t107261 = true := by
  decide +kernel
def t107260 : CertTree := (.conflictDup 3 5 6 8)
theorem t107260_ok : checkTreeNode 11 72 10 [3,5,0,1,9,7,4,6,0,2] [] [] t107260 = true := by
  decide +kernel
def t107259 : CertTree := (.conflictDup 2 4 6 8)
theorem t107259_ok : checkTreeNode 11 72 10 [3,5,9,1,0,7,4,6,0,2] [] [] t107259 = true := by
  decide +kernel
def t107258 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107258_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,4,6,0,2] [9] [] t107258 = true := by
  decide +kernel
def t107257 : CertTree := (.advance 5 7 t146422)
theorem t107257_ok : checkTreeNode 11 72 10 [3,5,0,1,0,6,4,0,7,2] [] [] t107257 = true := by
  dsimp only [t107257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146422_ok]
  decide +kernel
def t107256 : CertTree := (.conflictDup 6 8 8 10)
theorem t107256_ok : checkTreeNode 11 72 10 [3,5,0,1,0,6,4,7,9,2] [] [] t107256 = true := by
  decide +kernel
def t107255 : CertTree := (.conflictDup 3 5 5 7)
theorem t107255_ok : checkTreeNode 11 72 10 [3,5,0,1,9,6,4,7,0,2] [] [] t107255 = true := by
  decide +kernel
def t107254 : CertTree := (.conflictDup 0 3 5 8)
theorem t107254_ok : checkTreeNode 11 72 10 [3,5,9,1,0,6,4,7,0,2] [] [] t107254 = true := by
  decide +kernel
def t107253 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107253_ok : checkTreeNode 11 72 10 [3,5,0,1,0,6,4,7,0,2] [9] [] t107253 = true := by
  decide +kernel
def t107252 : CertTree := (.branch false t146418 [(2,t146419),(5,t146420),(7,t146421)])
theorem t107252_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,4,0,9,2] [] [] t107252 = true := by
  dsimp only [t107252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146418_ok,t146419_ok,t146420_ok,t146421_ok]
  decide +kernel
def t107251 : CertTree := (.branch false t146414 [(2,t146415),(5,t146416),(8,t146417)])
theorem t107251_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,4,9,0,2] [] [] t107251 = true := by
  dsimp only [t107251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146414_ok,t146415_ok,t146416_ok,t146417_ok]
  decide +kernel
def t107250 : CertTree := (.branch false t146410 [(2,t146411),(7,t146412),(8,t146413)])
theorem t107250_ok : checkTreeNode 11 72 10 [3,5,0,1,6,9,4,0,0,2] [] [] t107250 = true := by
  dsimp only [t107250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146410_ok,t146411_ok,t146412_ok,t146413_ok]
  decide +kernel
def t107249 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t107249_ok : checkTreeNode 11 72 10 [3,5,9,1,6,0,4,0,0,2] [] [] t107249 = true := by
  decide +kernel
def t107248 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t107248_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,4,0,0,2] [9] [] t107248 = true := by
  decide +kernel
def t107127 : CertTree := (.branch false t146288 [(2,t146289),(4,t146290),(5,t146291)])
theorem t107127_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,9,5,6,2] [] [] t107127 = true := by
  dsimp only [t107127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146288_ok,t146289_ok,t146290_ok,t146291_ok]
  decide +kernel
def t107126 : CertTree := (.branch false t146284 [(2,t146285),(4,t146286),(6,t146287)])
theorem t107126_ok : checkTreeNode 11 72 10 [3,4,0,1,0,9,0,5,6,2] [] [] t107126 = true := by
  dsimp only [t107126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146284_ok,t146285_ok,t146286_ok,t146287_ok]
  decide +kernel
def t107125 : CertTree := (.advance 3 5 t146283)
theorem t107125_ok : checkTreeNode 11 72 10 [3,4,0,1,9,0,0,5,6,2] [] [] t107125 = true := by
  dsimp only [t107125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146283_ok]
  decide +kernel
def t107124 : CertTree := (.conflictDup 1 3 7 10)
theorem t107124_ok : checkTreeNode 11 72 10 [3,4,9,1,0,0,0,5,6,2] [] [] t107124 = true := by
  decide +kernel
def t107123 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t107123_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,0,5,6,2] [9] [] t107123 = true := by
  decide +kernel
def t107122 : CertTree := (.conflictDup 5 7 7 10)
theorem t107122_ok : checkTreeNode 11 72 10 [3,4,0,1,0,9,6,5,8,2] [] [] t107122 = true := by
  decide +kernel
def t107121 : CertTree := (.conflictDup 3 5 8 10)
theorem t107121_ok : checkTreeNode 11 72 10 [3,4,0,1,9,0,6,5,8,2] [] [] t107121 = true := by
  decide +kernel
def t107120 : CertTree := (.conflictDup 2 4 8 10)
theorem t107120_ok : checkTreeNode 11 72 10 [3,4,9,1,0,0,6,5,8,2] [] [] t107120 = true := by
  decide +kernel
def t107119 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t107119_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,6,5,8,2] [9] [] t107119 = true := by
  decide +kernel
def t107118 : CertTree := (.conflictDup 6 8 8 10)
theorem t107118_ok : checkTreeNode 11 72 10 [3,4,0,1,0,8,6,5,9,2] [] [] t107118 = true := by
  decide +kernel
def t107117 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t107117_ok : checkTreeNode 11 72 10 [3,4,0,1,9,8,6,5,0,2] [] [] t107117 = true := by
  decide +kernel
def t107116 : CertTree := (.conflictDup 1 4 5 7)
theorem t107116_ok : checkTreeNode 11 72 10 [3,4,9,1,0,8,6,5,0,2] [] [] t107116 = true := by
  decide +kernel
def t107115 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107115_ok : checkTreeNode 11 72 10 [3,4,0,1,0,8,6,5,0,2] [9] [] t107115 = true := by
  decide +kernel
def t107114 : CertTree := (.branch false t146279 [(2,t146280),(5,t146281),(8,t146282)])
theorem t107114_ok : checkTreeNode 11 72 10 [3,4,0,1,8,0,6,5,0,2] [] [] t107114 = true := by
  dsimp only [t107114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146279_ok,t146280_ok,t146281_ok,t146282_ok]
  decide +kernel
def t107113 : CertTree := (.conflictDup 5 7 7 10)
theorem t107113_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,9,5,8,2] [] [] t107113 = true := by
  decide +kernel
def t107112 : CertTree := (.conflictDup 3 5 8 10)
theorem t107112_ok : checkTreeNode 11 72 10 [3,4,0,1,9,6,0,5,8,2] [] [] t107112 = true := by
  decide +kernel
def t107111 : CertTree := (.conflictDup 2 4 8 10)
theorem t107111_ok : checkTreeNode 11 72 10 [3,4,9,1,0,6,0,5,8,2] [] [] t107111 = true := by
  decide +kernel
def t107110 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107110_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,0,5,8,2] [9] [] t107110 = true := by
  decide +kernel
def t107109 : CertTree := (.conflictDup 5 7 7 9)
theorem t107109_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,8,5,9,2] [] [] t107109 = true := by
  decide +kernel
def t107108 : CertTree := (.advance 3 5 t146278)
theorem t107108_ok : checkTreeNode 11 72 10 [3,4,0,1,9,6,8,5,0,2] [] [] t107108 = true := by
  dsimp only [t107108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146278_ok]
  decide +kernel
def t107107 : CertTree := (.conflictDup 1 3 6 8)
theorem t107107_ok : checkTreeNode 11 72 10 [3,4,9,1,0,6,8,5,0,2] [] [] t107107 = true := by
  decide +kernel
def t107106 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107106_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,8,5,0,2] [9] [] t107106 = true := by
  decide +kernel
def t107105 : CertTree := (.branch false t146274 [(2,t146275),(6,t146276),(8,t146277)])
theorem t107105_ok : checkTreeNode 11 72 10 [3,4,0,1,8,6,0,5,0,2] [] [] t107105 = true := by
  dsimp only [t107105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146274_ok,t146275_ok,t146276_ok,t146277_ok]
  decide +kernel
def t107104 : CertTree := (.branch false t146270 [(2,t146271),(4,t146272),(5,t146273)])
theorem t107104_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,5,9,6,2] [] [] t107104 = true := by
  dsimp only [t107104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146270_ok,t146271_ok,t146272_ok,t146273_ok]
  decide +kernel
def t107103 : CertTree := (.branch false t146266 [(2,t146267),(4,t146268),(7,t146269)])
theorem t107103_ok : checkTreeNode 11 72 10 [3,4,0,1,0,9,5,0,6,2] [] [] t107103 = true := by
  dsimp only [t107103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146266_ok,t146267_ok,t146268_ok,t146269_ok]
  decide +kernel
def t107102 : CertTree := (.advance 3 5 t146265)
theorem t107102_ok : checkTreeNode 11 72 10 [3,4,0,1,9,0,5,0,6,2] [] [] t107102 = true := by
  dsimp only [t107102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146265_ok]
  decide +kernel
def t107101 : CertTree := (.dual 10 [(1,p 0x54a41c7962948),(4,p 0x84207962948)] [])
theorem t107101_ok : checkTreeNode 11 72 10 [3,4,9,1,0,0,5,0,6,2] [] [] t107101 = true := by
  decide +kernel
def t107100 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t107100_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,5,0,6,2] [9] [] t107100 = true := by
  decide +kernel
def t107099 : CertTree := (.conflictDup 5 7 7 9)
theorem t107099_ok : checkTreeNode 11 72 10 [3,4,0,1,0,9,5,6,8,2] [] [] t107099 = true := by
  decide +kernel
def t107098 : CertTree := (.conflictDup 3 5 8 10)
theorem t107098_ok : checkTreeNode 11 72 10 [3,4,0,1,9,0,5,6,8,2] [] [] t107098 = true := by
  decide +kernel
def t107097 : CertTree := (.conflictDup 2 4 8 10)
theorem t107097_ok : checkTreeNode 11 72 10 [3,4,9,1,0,0,5,6,8,2] [] [] t107097 = true := by
  decide +kernel
def t107096 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t107096_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,5,6,8,2] [9] [] t107096 = true := by
  decide +kernel
def t107095 : CertTree := (.conflictDup 6 8 8 10)
theorem t107095_ok : checkTreeNode 11 72 10 [3,4,0,1,0,8,5,6,9,2] [] [] t107095 = true := by
  decide +kernel
def t107094 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t107094_ok : checkTreeNode 11 72 10 [3,4,0,1,9,8,5,6,0,2] [] [] t107094 = true := by
  decide +kernel
def t107093 : CertTree := (.conflictDup 1 3 5 7)
theorem t107093_ok : checkTreeNode 11 72 10 [3,4,9,1,0,8,5,6,0,2] [] [] t107093 = true := by
  decide +kernel
def t107092 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107092_ok : checkTreeNode 11 72 10 [3,4,0,1,0,8,5,6,0,2] [9] [] t107092 = true := by
  decide +kernel
def t107091 : CertTree := (.branch false t146261 [(2,t146262),(5,t146263),(8,t146264)])
theorem t107091_ok : checkTreeNode 11 72 10 [3,4,0,1,8,0,5,6,0,2] [] [] t107091 = true := by
  dsimp only [t107091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146261_ok,t146262_ok,t146263_ok,t146264_ok]
  decide +kernel
def t107090 : CertTree := (.advance 8 10 t146260)
theorem t107090_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,5,9,8,2] [] [] t107090 = true := by
  dsimp only [t107090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146260_ok]
  decide +kernel
def t107089 : CertTree := (.conflictDup 3 5 8 10)
theorem t107089_ok : checkTreeNode 11 72 10 [3,4,0,1,9,6,5,0,8,2] [] [] t107089 = true := by
  decide +kernel
def t107088 : CertTree := (.conflictDup 2 4 8 10)
theorem t107088_ok : checkTreeNode 11 72 10 [3,4,9,1,0,6,5,0,8,2] [] [] t107088 = true := by
  decide +kernel
def t107087 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107087_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,5,0,8,2] [9] [] t107087 = true := by
  decide +kernel
def t107086 : CertTree := (.conflictDup 5 7 8 10)
theorem t107086_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,5,8,9,2] [] [] t107086 = true := by
  decide +kernel
def t107085 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t107085_ok : checkTreeNode 11 72 10 [3,4,0,1,9,6,5,8,0,2] [] [] t107085 = true := by
  decide +kernel
def t107084 : CertTree := (.conflictDup 1 3 6 8)
theorem t107084_ok : checkTreeNode 11 72 10 [3,4,9,1,0,6,5,8,0,2] [] [] t107084 = true := by
  decide +kernel
def t107083 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t107083_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,5,8,0,2] [9] [] t107083 = true := by
  decide +kernel
def t107082 : CertTree := (.branch false t146256 [(2,t146257),(7,t146258),(8,t146259)])
theorem t107082_ok : checkTreeNode 11 72 10 [3,4,0,1,8,6,5,0,0,2] [] [] t107082 = true := by
  dsimp only [t107082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146256_ok,t146257_ok,t146258_ok,t146259_ok]
  decide +kernel
def t67863 : CertTree := (.dual 10000 [(263,p 0xaa241481ca3162882),(1316,p 0x89a314814a3122082)] [])
theorem t67863_ok : checkTreeNode 11 72 9 [3,0,5,1,0,0,4,8,7,2] [] [] t67863 = true := by
  decide +kernel
def t67862 : CertTree := (.advance 8 10 t107267)
theorem t67862_ok : checkTreeNode 11 72 9 [3,0,5,1,0,8,4,0,7,2] [] [] t67862 = true := by
  dsimp only [t67862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107267_ok]
  decide +kernel
def t67861 : CertTree := (.conflictDup 3 5 8 10)
theorem t67861_ok : checkTreeNode 11 72 9 [3,0,5,1,8,0,4,0,7,2] [] [] t67861 = true := by
  decide +kernel
def t67860 : CertTree := (.dual 10002 [(1429,p 0xa92838f2c52902946),(2857,p 0x84207962948),(1428,p 0x318c)] [])
theorem t67860_ok : checkTreeNode 11 72 9 [3,8,5,1,0,0,4,0,7,2] [] [] t67860 = true := by
  decide +kernel
def t67859 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67859_ok : checkTreeNode 11 72 9 [3,0,5,1,0,0,4,0,7,2] [8] [] t67859 = true := by
  decide +kernel
def t67858 : CertTree := (.branch false t107263 [(1,t107264),(4,t107265),(7,t107266)])
theorem t67858_ok : checkTreeNode 11 72 9 [3,0,5,1,0,7,4,0,8,2] [] [] t67858 = true := by
  dsimp only [t67858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107263_ok,t107264_ok,t107265_ok,t107266_ok]
  decide +kernel
def t67857 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e25261e394818a3122082),(833,p 0x2a525029271a314814a3122082),(278,p 0x1529281a314814a3122082)] [])
theorem t67857_ok : checkTreeNode 11 72 9 [3,0,5,1,0,7,4,8,0,2] [] [] t67857 = true := by
  decide +kernel
def t67856 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t67856_ok : checkTreeNode 11 72 9 [3,0,5,1,8,7,4,0,0,2] [] [] t67856 = true := by
  decide +kernel
def t67855 : CertTree := (.conflictDup 0 2 5 7)
theorem t67855_ok : checkTreeNode 11 72 9 [3,8,5,1,0,7,4,0,0,2] [] [] t67855 = true := by
  decide +kernel
def t67854 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t67854_ok : checkTreeNode 11 72 9 [3,0,5,1,0,7,4,0,0,2] [8] [] t67854 = true := by
  decide +kernel
def t67853 : CertTree := (.advance 8 10 t107262)
theorem t67853_ok : checkTreeNode 11 72 9 [3,5,0,1,0,0,4,6,7,2] [] [] t67853 = true := by
  dsimp only [t67853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107262_ok]
  decide +kernel
def t67852 : CertTree := (.branch false t107258 [(2,t107259),(4,t107260),(8,t107261)])
theorem t67852_ok : checkTreeNode 11 72 9 [3,5,0,1,0,7,4,6,0,2] [] [] t67852 = true := by
  dsimp only [t67852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107258_ok,t107259_ok,t107260_ok,t107261_ok]
  decide +kernel
def t67851 : CertTree := (.advance 8 10 t107257)
theorem t67851_ok : checkTreeNode 11 72 9 [3,5,0,1,0,6,4,0,7,2] [] [] t67851 = true := by
  dsimp only [t67851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107257_ok]
  decide +kernel
def t67850 : CertTree := (.branch false t107253 [(2,t107254),(4,t107255),(8,t107256)])
theorem t67850_ok : checkTreeNode 11 72 9 [3,5,0,1,0,6,4,7,0,2] [] [] t67850 = true := by
  dsimp only [t67850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107253_ok,t107254_ok,t107255_ok,t107256_ok]
  decide +kernel
def t67849 : CertTree := (.branch false t107248 [(2,t107249),(5,t107250),(7,t107251),(8,t107252)])
theorem t67849_ok : checkTreeNode 11 72 9 [3,5,0,1,6,0,4,0,0,2] [] [] t67849 = true := by
  dsimp only [t67849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107248_ok,t107249_ok,t107250_ok,t107251_ok,t107252_ok]
  decide +kernel
def t67721 : CertTree := (.branch false t107123 [(2,t107124),(4,t107125),(5,t107126),(6,t107127)])
theorem t67721_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,0,5,6,2] [] [] t67721 = true := by
  dsimp only [t67721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107123_ok,t107124_ok,t107125_ok,t107126_ok,t107127_ok]
  decide +kernel
def t67720 : CertTree := (.branch false t107119 [(2,t107120),(4,t107121),(5,t107122)])
theorem t67720_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,6,5,8,2] [] [] t67720 = true := by
  dsimp only [t67720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107119_ok,t107120_ok,t107121_ok,t107122_ok]
  decide +kernel
def t67719 : CertTree := (.branch false t107115 [(2,t107116),(4,t107117),(8,t107118)])
theorem t67719_ok : checkTreeNode 11 72 9 [3,4,0,1,0,8,6,5,0,2] [] [] t67719 = true := by
  dsimp only [t67719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107115_ok,t107116_ok,t107117_ok,t107118_ok]
  decide +kernel
def t67718 : CertTree := (.advance 3 5 t107114)
theorem t67718_ok : checkTreeNode 11 72 9 [3,4,0,1,8,0,6,5,0,2] [] [] t67718 = true := by
  dsimp only [t67718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107114_ok]
  decide +kernel
def t67717 : CertTree := (.dual 10000 [(3333,p 0xa92940f2c52902946),(3334,p 0x318c)] [])
theorem t67717_ok : checkTreeNode 11 72 9 [3,4,8,1,0,0,6,5,0,2] [] [] t67717 = true := by
  decide +kernel
def t67716 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t67716_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,6,5,0,2] [8] [] t67716 = true := by
  decide +kernel
def t67715 : CertTree := (.branch false t107110 [(2,t107111),(4,t107112),(6,t107113)])
theorem t67715_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,0,5,8,2] [] [] t67715 = true := by
  dsimp only [t67715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107110_ok,t107111_ok,t107112_ok,t107113_ok]
  decide +kernel
def t67714 : CertTree := (.branch false t107106 [(2,t107107),(4,t107108),(8,t107109)])
theorem t67714_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,8,5,0,2] [] [] t67714 = true := by
  dsimp only [t67714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107106_ok,t107107_ok,t107108_ok,t107109_ok]
  decide +kernel
def t67713 : CertTree := (.advance 3 5 t107105)
theorem t67713_ok : checkTreeNode 11 72 9 [3,4,0,1,8,6,0,5,0,2] [] [] t67713 = true := by
  dsimp only [t67713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107105_ok]
  decide +kernel
def t67712 : CertTree := (.dual 20 [(4,p 0x1529282241cc3462902946),(1,p 0x1529282241cc)] [])
theorem t67712_ok : checkTreeNode 11 72 9 [3,4,8,1,0,6,0,5,0,2] [] [] t67712 = true := by
  decide +kernel
def t67711 : CertTree := (.dual 7 [(1,p 0xa94941520e61e31482c418820c2)] [])
theorem t67711_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,0,5,0,2] [8] [] t67711 = true := by
  decide +kernel
def t67710 : CertTree := (.branch false t107100 [(2,t107101),(4,t107102),(5,t107103),(7,t107104)])
theorem t67710_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,5,0,6,2] [] [] t67710 = true := by
  dsimp only [t67710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107100_ok,t107101_ok,t107102_ok,t107103_ok,t107104_ok]
  decide +kernel
def t67709 : CertTree := (.branch false t107096 [(2,t107097),(4,t107098),(5,t107099)])
theorem t67709_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,5,6,8,2] [] [] t67709 = true := by
  dsimp only [t67709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107096_ok,t107097_ok,t107098_ok,t107099_ok]
  decide +kernel
def t67708 : CertTree := (.branch false t107092 [(2,t107093),(4,t107094),(8,t107095)])
theorem t67708_ok : checkTreeNode 11 72 9 [3,4,0,1,0,8,5,6,0,2] [] [] t67708 = true := by
  dsimp only [t67708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107092_ok,t107093_ok,t107094_ok,t107095_ok]
  decide +kernel
def t67707 : CertTree := (.advance 3 5 t107091)
theorem t67707_ok : checkTreeNode 11 72 9 [3,4,0,1,8,0,5,6,0,2] [] [] t67707 = true := by
  dsimp only [t67707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107091_ok]
  decide +kernel
def t67706 : CertTree := (.dual 10000 [(3333,p 0xa92940f2c52902946),(3334,p 0x318c)] [])
theorem t67706_ok : checkTreeNode 11 72 9 [3,4,8,1,0,0,5,6,0,2] [] [] t67706 = true := by
  decide +kernel
def t67705 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t67705_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,5,6,0,2] [8] [] t67705 = true := by
  decide +kernel
def t67704 : CertTree := (.branch false t107087 [(2,t107088),(4,t107089),(7,t107090)])
theorem t67704_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,5,0,8,2] [] [] t67704 = true := by
  dsimp only [t67704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107087_ok,t107088_ok,t107089_ok,t107090_ok]
  decide +kernel
def t67703 : CertTree := (.branch false t107083 [(2,t107084),(4,t107085),(8,t107086)])
theorem t67703_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,5,8,0,2] [] [] t67703 = true := by
  dsimp only [t67703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107083_ok,t107084_ok,t107085_ok,t107086_ok]
  decide +kernel
def t67702 : CertTree := (.advance 3 5 t107082)
theorem t67702_ok : checkTreeNode 11 72 9 [3,4,0,1,8,6,5,0,0,2] [] [] t67702 = true := by
  dsimp only [t67702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107082_ok]
  decide +kernel
def t67701 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t67701_ok : checkTreeNode 11 72 9 [3,4,8,1,0,6,5,0,0,2] [] [] t67701 = true := by
  decide +kernel
def t67700 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t67700_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,5,0,0,2] [8] [] t67700 = true := by
  decide +kernel
def t36317 : CertTree := (.branch false t67859 [(1,t67860),(4,t67861),(5,t67862),(7,t67863)])
theorem t36317_ok : checkTreeNode 11 72 8 [3,0,5,1,0,0,4,0,7,2] [] [] t36317 = true := by
  dsimp only [t36317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67859_ok,t67860_ok,t67861_ok,t67862_ok,t67863_ok]
  decide +kernel
def t36316 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t36316_ok : checkTreeNode 11 72 8 [3,0,5,1,0,0,4,7,0,2] [] [] t36316 = true := by
  decide +kernel
def t36315 : CertTree := (.branch false t67854 [(1,t67855),(4,t67856),(7,t67857),(8,t67858)])
theorem t36315_ok : checkTreeNode 11 72 8 [3,0,5,1,0,7,4,0,0,2] [] [] t36315 = true := by
  dsimp only [t36315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67854_ok,t67855_ok,t67856_ok,t67857_ok,t67858_ok]
  decide +kernel
def t36314 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t36314_ok : checkTreeNode 11 72 8 [3,0,5,1,7,0,4,0,0,2] [] [] t36314 = true := by
  decide +kernel
def t36313 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t36313_ok : checkTreeNode 11 72 8 [3,7,5,1,0,0,4,0,0,2] [] [] t36313 = true := by
  decide +kernel
def t36312 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t36312_ok : checkTreeNode 11 72 8 [3,0,5,1,0,0,4,0,0,2] [7] [] t36312 = true := by
  decide +kernel
def t36311 : CertTree := (.advance 0 2 t67853)
theorem t36311_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,4,6,7,2] [] [] t36311 = true := by
  dsimp only [t36311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67853_ok]
  decide +kernel
def t36310 : CertTree := (.advance 0 2 t67852)
theorem t36310_ok : checkTreeNode 11 72 8 [3,5,0,1,0,7,4,6,0,2] [] [] t36310 = true := by
  dsimp only [t36310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67852_ok]
  decide +kernel
def t36309 : CertTree := (.conflictDup 0 2 3 5)
theorem t36309_ok : checkTreeNode 11 72 8 [3,5,0,1,7,0,4,6,0,2] [] [] t36309 = true := by
  decide +kernel
def t36308 : CertTree := (.conflictDup 0 2 2 4)
theorem t36308_ok : checkTreeNode 11 72 8 [3,5,7,1,0,0,4,6,0,2] [] [] t36308 = true := by
  decide +kernel
def t36307 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t36307_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,4,6,0,2] [7] [] t36307 = true := by
  decide +kernel
def t36306 : CertTree := (.advance 0 2 t67851)
theorem t36306_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,4,0,7,2] [] [] t36306 = true := by
  dsimp only [t36306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67851_ok]
  decide +kernel
def t36305 : CertTree := (.advance 0 2 t67850)
theorem t36305_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,4,7,0,2] [] [] t36305 = true := by
  dsimp only [t36305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67850_ok]
  decide +kernel
def t36304 : CertTree := (.conflictDup 0 2 3 5)
theorem t36304_ok : checkTreeNode 11 72 8 [3,5,0,1,7,6,4,0,0,2] [] [] t36304 = true := by
  decide +kernel
def t36303 : CertTree := (.conflictDup 0 2 2 4)
theorem t36303_ok : checkTreeNode 11 72 8 [3,5,7,1,0,6,4,0,0,2] [] [] t36303 = true := by
  decide +kernel
def t36302 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t36302_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,4,0,0,2] [7] [] t36302 = true := by
  decide +kernel
def t36301 : CertTree := (.advance 0 2 t67849)
theorem t36301_ok : checkTreeNode 11 72 8 [3,5,0,1,6,0,4,0,0,2] [] [] t36301 = true := by
  dsimp only [t36301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67849_ok]
  decide +kernel
def t36210 : CertTree := (.advance 8 10 t67721)
theorem t36210_ok : checkTreeNode 11 72 8 [3,4,0,1,0,0,0,5,6,2] [] [] t36210 = true := by
  dsimp only [t36210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67721_ok]
  decide +kernel
def t36209 : CertTree := (.branch false t67716 [(2,t67717),(4,t67718),(5,t67719),(8,t67720)])
theorem t36209_ok : checkTreeNode 11 72 8 [3,4,0,1,0,0,6,5,0,2] [] [] t36209 = true := by
  dsimp only [t36209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67716_ok,t67717_ok,t67718_ok,t67719_ok,t67720_ok]
  decide +kernel
def t36208 : CertTree := (.branch false t67711 [(2,t67712),(4,t67713),(6,t67714),(8,t67715)])
theorem t36208_ok : checkTreeNode 11 72 8 [3,4,0,1,0,6,0,5,0,2] [] [] t36208 = true := by
  dsimp only [t36208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67711_ok,t67712_ok,t67713_ok,t67714_ok,t67715_ok]
  decide +kernel
def t36207 : CertTree := (.advance 8 10 t67710)
theorem t36207_ok : checkTreeNode 11 72 8 [3,4,0,1,0,0,5,0,6,2] [] [] t36207 = true := by
  dsimp only [t36207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67710_ok]
  decide +kernel
def t36206 : CertTree := (.branch false t67705 [(2,t67706),(4,t67707),(5,t67708),(8,t67709)])
theorem t36206_ok : checkTreeNode 11 72 8 [3,4,0,1,0,0,5,6,0,2] [] [] t36206 = true := by
  dsimp only [t36206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67705_ok,t67706_ok,t67707_ok,t67708_ok,t67709_ok]
  decide +kernel
def t36205 : CertTree := (.branch false t67700 [(2,t67701),(4,t67702),(7,t67703),(8,t67704)])
theorem t36205_ok : checkTreeNode 11 72 8 [3,4,0,1,0,6,5,0,0,2] [] [] t36205 = true := by
  dsimp only [t36205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67700_ok,t67701_ok,t67702_ok,t67703_ok,t67704_ok]
  decide +kernel
def t16780 : CertTree := (.branch false t36312 [(1,t36313),(4,t36314),(5,t36315),(7,t36316),(8,t36317)])
theorem t16780_ok : checkTreeNode 11 72 7 [3,0,5,1,0,0,4,0,0,2] [] [] t16780 = true := by
  dsimp only [t16780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36312_ok,t36313_ok,t36314_ok,t36315_ok,t36316_ok,t36317_ok]
  decide +kernel
def t16779 : CertTree := (.conflictDup 0 2 8 10)
theorem t16779_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,4,0,6,2] [] [] t16779 = true := by
  decide +kernel
def t16778 : CertTree := (.branch false t36307 [(2,t36308),(4,t36309),(5,t36310),(8,t36311)])
theorem t16778_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,4,6,0,2] [] [] t16778 = true := by
  dsimp only [t16778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36307_ok,t36308_ok,t36309_ok,t36310_ok,t36311_ok]
  decide +kernel
def t16777 : CertTree := (.branch false t36302 [(2,t36303),(4,t36304),(7,t36305),(8,t36306)])
theorem t16777_ok : checkTreeNode 11 72 7 [3,5,0,1,0,6,4,0,0,2] [] [] t16777 = true := by
  dsimp only [t16777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36302_ok,t36303_ok,t36304_ok,t36305_ok,t36306_ok]
  decide +kernel
def t16776 : CertTree := (.advance 3 5 t36301)
theorem t16776_ok : checkTreeNode 11 72 7 [3,5,0,1,6,0,4,0,0,2] [] [] t16776 = true := by
  dsimp only [t16776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36301_ok]
  decide +kernel
def t16775 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t16775_ok : checkTreeNode 11 72 7 [3,5,6,1,0,0,4,0,0,2] [] [] t16775 = true := by
  decide +kernel
def t16774 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t16774_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,4,0,0,2] [6] [] t16774 = true := by
  decide +kernel
def t16734 : CertTree := (.advance 0 2 t36210)
theorem t16734_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,0,5,6,2] [] [] t16734 = true := by
  dsimp only [t16734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36210_ok]
  decide +kernel
def t16733 : CertTree := (.advance 0 2 t36209)
theorem t16733_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,6,5,0,2] [] [] t16733 = true := by
  dsimp only [t16733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36209_ok]
  decide +kernel
def t16732 : CertTree := (.advance 0 2 t36208)
theorem t16732_ok : checkTreeNode 11 72 7 [3,4,0,1,0,6,0,5,0,2] [] [] t16732 = true := by
  dsimp only [t16732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36208_ok]
  decide +kernel
def t16731 : CertTree := (.conflictDup 0 2 3 5)
theorem t16731_ok : checkTreeNode 11 72 7 [3,4,0,1,6,0,0,5,0,2] [] [] t16731 = true := by
  decide +kernel
def t16730 : CertTree := (.conflictDup 0 2 2 4)
theorem t16730_ok : checkTreeNode 11 72 7 [3,4,6,1,0,0,0,5,0,2] [] [] t16730 = true := by
  decide +kernel
def t16729 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16729_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,0,5,0,2] [6] [] t16729 = true := by
  decide +kernel
def t16728 : CertTree := (.advance 0 2 t36207)
theorem t16728_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,5,0,6,2] [] [] t16728 = true := by
  dsimp only [t16728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36207_ok]
  decide +kernel
def t16727 : CertTree := (.advance 0 2 t36206)
theorem t16727_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,5,6,0,2] [] [] t16727 = true := by
  dsimp only [t16727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36206_ok]
  decide +kernel
def t16726 : CertTree := (.advance 0 2 t36205)
theorem t16726_ok : checkTreeNode 11 72 7 [3,4,0,1,0,6,5,0,0,2] [] [] t16726 = true := by
  dsimp only [t16726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36205_ok]
  decide +kernel
def t16725 : CertTree := (.conflictDup 0 2 3 5)
theorem t16725_ok : checkTreeNode 11 72 7 [3,4,0,1,6,0,5,0,0,2] [] [] t16725 = true := by
  decide +kernel
def t16724 : CertTree := (.conflictDup 0 2 2 4)
theorem t16724_ok : checkTreeNode 11 72 7 [3,4,6,1,0,0,5,0,0,2] [] [] t16724 = true := by
  decide +kernel
def t16723 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t16723_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,5,0,0,2] [6] [] t16723 = true := by
  decide +kernel
def t5925 : CertTree := (.advance 2 4 t16780)
theorem t5925_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,4,0,0,2] [] [] t5925 = true := by
  dsimp only [t5925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16780_ok]
  decide +kernel
def t5924 : CertTree := (.branch false t16774 [(2,t16775),(4,t16776),(5,t16777),(7,t16778),(8,t16779)])
theorem t5924_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,4,0,0,2] [] [] t5924 = true := by
  dsimp only [t5924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16774_ok,t16775_ok,t16776_ok,t16777_ok,t16778_ok,t16779_ok]
  decide +kernel
def t5923 : CertTree := (.dual 30 [(1,p 0x2aa9483954472906962882),(2,p 0x2aa9483913c62905922082),(2,p 0xa94840f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t5923_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,4,0,0,2] [5] [] t5923 = true := by
  decide +kernel
def t5913 : CertTree := (.conflictDup 0 2 8 10)
theorem t5913_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,0,5,2] [] [] t5913 = true := by
  decide +kernel
def t5912 : CertTree := (.branch false t16729 [(2,t16730),(4,t16731),(5,t16732),(6,t16733),(8,t16734)])
theorem t5912_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,5,0,2] [] [] t5912 = true := by
  dsimp only [t5912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16729_ok,t16730_ok,t16731_ok,t16732_ok,t16733_ok,t16734_ok]
  decide +kernel
def t5911 : CertTree := (.branch false t16723 [(2,t16724),(4,t16725),(5,t16726),(7,t16727),(8,t16728)])
theorem t5911_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,5,0,0,2] [] [] t5911 = true := by
  dsimp only [t5911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16723_ok,t16724_ok,t16725_ok,t16726_ok,t16727_ok,t16728_ok]
  decide +kernel
end Pure11L72
