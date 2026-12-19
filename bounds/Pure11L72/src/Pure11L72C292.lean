import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229657 : CertTree := (.conflictDup 0 3 6 10)
theorem t229657_ok : checkTreeNode 11 72 17 [2,7,16,1,5,13,10,4,8,3] [] [] t229657 = true := by
  decide +kernel
def t229656 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229656_ok : checkTreeNode 11 72 17 [2,7,0,1,5,13,10,4,8,3] [16] [] t229656 = true := by
  decide +kernel
def t229655 : CertTree := (.conflictDup 1 3 6 10)
theorem t229655_ok : checkTreeNode 11 72 17 [2,5,16,1,14,11,8,4,6,3] [] [] t229655 = true := by
  decide +kernel
def t229654 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229654_ok : checkTreeNode 11 72 17 [2,5,0,1,14,11,8,4,6,3] [16] [] t229654 = true := by
  decide +kernel
def t228125 : CertTree := (.branch false t229656 [(2,t229657)])
theorem t228125_ok : checkTreeNode 11 72 16 [2,7,0,1,5,13,10,4,8,3] [] [] t228125 = true := by
  dsimp only [t228125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229656_ok,t229657_ok]
  decide +kernel
def t228124 : CertTree := (.branch false t229654 [(2,t229655)])
theorem t228124_ok : checkTreeNode 11 72 16 [2,5,0,1,14,11,8,4,6,3] [] [] t228124 = true := by
  dsimp only [t228124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229654_ok,t229655_ok]
  decide +kernel
def t228123 : CertTree := (.conflictDup 2 5 6 10)
theorem t228123_ok : checkTreeNode 11 72 16 [2,5,15,1,11,8,14,4,6,3] [] [] t228123 = true := by
  decide +kernel
def t228122 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228122_ok : checkTreeNode 11 72 16 [2,5,0,1,11,8,14,4,6,3] [15] [] t228122 = true := by
  decide +kernel
def t225112 : CertTree := (.conflictDup 2 6 6 9)
theorem t225112_ok : checkTreeNode 11 72 15 [2,0,7,1,11,5,14,4,6,3] [] [] t225112 = true := by
  decide +kernel
def t225111 : CertTree := (.conflictDup 0 2 4 6)
theorem t225111_ok : checkTreeNode 11 72 15 [2,14,7,1,11,5,0,4,6,3] [] [] t225111 = true := by
  decide +kernel
def t225110 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t225110_ok : checkTreeNode 11 72 15 [2,0,7,1,11,5,0,4,6,3] [14] [] t225110 = true := by
  decide +kernel
def t225109 : CertTree := (.conflictDup 3 6 6 9)
theorem t225109_ok : checkTreeNode 11 72 15 [2,8,0,1,5,14,7,4,9,3] [] [] t225109 = true := by
  decide +kernel
def t225108 : CertTree := (.conflictDup 1 4 6 10)
theorem t225108_ok : checkTreeNode 11 72 15 [2,8,14,1,5,0,7,4,9,3] [] [] t225108 = true := by
  decide +kernel
def t225107 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t225107_ok : checkTreeNode 11 72 15 [2,8,0,1,5,0,7,4,9,3] [14] [] t225107 = true := by
  decide +kernel
def t225106 : CertTree := (.advance 7 10 t228125)
theorem t225106_ok : checkTreeNode 11 72 15 [2,7,0,1,5,13,10,4,8,3] [] [] t225106 = true := by
  dsimp only [t225106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228125_ok]
  decide +kernel
def t225105 : CertTree := (.advance 3 5 t228124)
theorem t225105_ok : checkTreeNode 11 72 15 [2,5,0,1,14,11,8,4,6,3] [] [] t225105 = true := by
  dsimp only [t225105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228124_ok]
  decide +kernel
def t225104 : CertTree := (.conflictDup 0 3 6 10)
theorem t225104_ok : checkTreeNode 11 72 15 [2,5,14,1,0,11,8,4,6,3] [] [] t225104 = true := by
  decide +kernel
def t225103 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t225103_ok : checkTreeNode 11 72 15 [2,5,0,1,0,11,8,4,6,3] [14] [] t225103 = true := by
  decide +kernel
def t225102 : CertTree := (.branch false t228122 [(2,t228123)])
theorem t225102_ok : checkTreeNode 11 72 15 [2,5,0,1,11,8,14,4,6,3] [] [] t225102 = true := by
  dsimp only [t225102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228122_ok,t228123_ok]
  decide +kernel
def t225101 : CertTree := (.conflictDup 1 3 4 6)
theorem t225101_ok : checkTreeNode 11 72 15 [2,5,14,1,11,8,0,4,6,3] [] [] t225101 = true := by
  decide +kernel
def t225100 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225100_ok : checkTreeNode 11 72 15 [2,5,0,1,11,8,0,4,6,3] [14] [] t225100 = true := by
  decide +kernel
def t218551 : CertTree := (.branch false t225110 [(1,t225111),(6,t225112)])
theorem t218551_ok : checkTreeNode 11 72 14 [2,0,7,1,11,5,0,4,6,3] [] [] t218551 = true := by
  dsimp only [t218551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225110_ok,t225111_ok,t225112_ok]
  decide +kernel
def t218550 : CertTree := (.branch false t225107 [(2,t225108),(5,t225109)])
theorem t218550_ok : checkTreeNode 11 72 14 [2,8,0,1,5,0,7,4,9,3] [] [] t218550 = true := by
  dsimp only [t218550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225107_ok,t225108_ok,t225109_ok]
  decide +kernel
def t218549 : CertTree := (.advance 6 8 t225106)
theorem t218549_ok : checkTreeNode 11 72 14 [2,7,0,1,5,13,10,4,8,3] [] [] t218549 = true := by
  dsimp only [t218549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225106_ok]
  decide +kernel
def t218548 : CertTree := (.conflictDup 0 3 6 9)
theorem t218548_ok : checkTreeNode 11 72 14 [2,7,13,1,5,0,10,4,8,3] [] [] t218548 = true := by
  decide +kernel
def t218547 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218547_ok : checkTreeNode 11 72 14 [2,7,0,1,5,0,10,4,8,3] [13] [] t218547 = true := by
  decide +kernel
def t218546 : CertTree := (.branch false t225103 [(2,t225104),(4,t225105)])
theorem t218546_ok : checkTreeNode 11 72 14 [2,5,0,1,0,11,8,4,6,3] [] [] t218546 = true := by
  dsimp only [t218546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225103_ok,t225104_ok,t225105_ok]
  decide +kernel
def t218545 : CertTree := (.branch false t225100 [(2,t225101),(6,t225102)])
theorem t218545_ok : checkTreeNode 11 72 14 [2,5,0,1,11,8,0,4,6,3] [] [] t218545 = true := by
  dsimp only [t218545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225100_ok,t225101_ok,t225102_ok]
  decide +kernel
def t204425 : CertTree := (.advance 7 10 t218551)
theorem t204425_ok : checkTreeNode 11 72 13 [2,0,7,1,11,5,0,4,6,3] [] [] t204425 = true := by
  dsimp only [t204425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218551_ok]
  decide +kernel
def t204424 : CertTree := (.advance 7 9 t218550)
theorem t204424_ok : checkTreeNode 11 72 13 [2,8,0,1,5,0,7,4,9,3] [] [] t204424 = true := by
  dsimp only [t204424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218550_ok]
  decide +kernel
def t204423 : CertTree := (.branch false t218547 [(2,t218548),(5,t218549)])
theorem t204423_ok : checkTreeNode 11 72 13 [2,7,0,1,5,0,10,4,8,3] [] [] t204423 = true := by
  dsimp only [t204423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218547_ok,t218548_ok,t218549_ok]
  decide +kernel
def t204422 : CertTree := (.advance 7 10 t218546)
theorem t204422_ok : checkTreeNode 11 72 13 [2,5,0,1,0,11,8,4,6,3] [] [] t204422 = true := by
  dsimp only [t204422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218546_ok]
  decide +kernel
def t204421 : CertTree := (.conflictDup 3 5 7 10)
theorem t204421_ok : checkTreeNode 11 72 13 [2,5,0,1,12,8,11,4,6,3] [] [] t204421 = true := by
  decide +kernel
def t204420 : CertTree := (.conflictDup 2 4 7 10)
theorem t204420_ok : checkTreeNode 11 72 13 [2,5,12,1,0,8,11,4,6,3] [] [] t204420 = true := by
  decide +kernel
def t204419 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t204419_ok : checkTreeNode 11 72 13 [2,5,0,1,0,8,11,4,6,3] [12] [] t204419 = true := by
  decide +kernel
def t204418 : CertTree := (.advance 7 10 t218545)
theorem t204418_ok : checkTreeNode 11 72 13 [2,5,0,1,11,8,0,4,6,3] [] [] t204418 = true := by
  dsimp only [t204418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218545_ok]
  decide +kernel
def t204417 : CertTree := (.conflictDup 5 7 7 10)
theorem t204417_ok : checkTreeNode 11 72 13 [2,5,0,1,8,12,6,4,11,3] [] [] t204417 = true := by
  decide +kernel
def t204416 : CertTree := (.conflictDup 1 4 7 10)
theorem t204416_ok : checkTreeNode 11 72 13 [2,5,12,1,8,0,6,4,11,3] [] [] t204416 = true := by
  decide +kernel
def t204415 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204415_ok : checkTreeNode 11 72 13 [2,5,0,1,8,0,6,4,11,3] [12] [] t204415 = true := by
  decide +kernel
def t204414 : CertTree := (.conflictDup 4 6 7 10)
theorem t204414_ok : checkTreeNode 11 72 13 [2,5,0,1,8,11,6,4,12,3] [] [] t204414 = true := by
  decide +kernel
def t204413 : CertTree := (.conflictDup 2 5 5 8)
theorem t204413_ok : checkTreeNode 11 72 13 [2,5,12,1,8,11,6,4,0,3] [] [] t204413 = true := by
  decide +kernel
def t204412 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t204412_ok : checkTreeNode 11 72 13 [2,5,0,1,8,11,6,4,0,3] [12] [] t204412 = true := by
  decide +kernel
def t178998 : CertTree := (.dual 7 [(1,p 0x1e314818a3122082)] [])
theorem t178998_ok : checkTreeNode 11 72 12 [2,0,7,1,0,5,11,4,6,3] [] [] t178998 = true := by
  decide +kernel
def t178997 : CertTree := (.advance 3 5 t204425)
theorem t178997_ok : checkTreeNode 11 72 12 [2,0,7,1,11,5,0,4,6,3] [] [] t178997 = true := by
  dsimp only [t178997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204425_ok]
  decide +kernel
def t178996 : CertTree := (.conflictDup 0 2 7 10)
theorem t178996_ok : checkTreeNode 11 72 12 [2,11,7,1,0,5,0,4,6,3] [] [] t178996 = true := by
  decide +kernel
def t178995 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t178995_ok : checkTreeNode 11 72 12 [2,0,7,1,0,5,0,4,6,3] [11] [] t178995 = true := by
  decide +kernel
def t178994 : CertTree := (.advance 8 10 t204424)
theorem t178994_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,7,4,9,3] [] [] t178994 = true := by
  dsimp only [t178994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204424_ok]
  decide +kernel
def t178993 : CertTree := (.advance 7 9 t204423)
theorem t178993_ok : checkTreeNode 11 72 12 [2,7,0,1,5,0,10,4,8,3] [] [] t178993 = true := by
  dsimp only [t178993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204423_ok]
  decide +kernel
def t178992 : CertTree := (.conflictDup 3 6 7 10)
theorem t178992_ok : checkTreeNode 11 72 12 [2,7,0,1,5,11,8,4,10,3] [] [] t178992 = true := by
  decide +kernel
def t178991 : CertTree := (.conflictDup 2 5 7 10)
theorem t178991_ok : checkTreeNode 11 72 12 [2,7,11,1,5,0,8,4,10,3] [] [] t178991 = true := by
  decide +kernel
def t178990 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178990_ok : checkTreeNode 11 72 12 [2,7,0,1,5,0,8,4,10,3] [11] [] t178990 = true := by
  decide +kernel
def t178989 : CertTree := (.advance 6 8 t204422)
theorem t178989_ok : checkTreeNode 11 72 12 [2,5,0,1,0,11,8,4,6,3] [] [] t178989 = true := by
  dsimp only [t178989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204422_ok]
  decide +kernel
def t178988 : CertTree := (.conflictDup 3 5 6 8)
theorem t178988_ok : checkTreeNode 11 72 12 [2,5,0,1,11,0,8,4,6,3] [] [] t178988 = true := by
  decide +kernel
def t178987 : CertTree := (.conflictDup 0 3 6 9)
theorem t178987_ok : checkTreeNode 11 72 12 [2,5,11,1,0,0,8,4,6,3] [] [] t178987 = true := by
  decide +kernel
def t178986 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t178986_ok : checkTreeNode 11 72 12 [2,5,0,1,0,0,8,4,6,3] [11] [] t178986 = true := by
  decide +kernel
def t178985 : CertTree := (.branch false t204419 [(2,t204420),(4,t204421)])
theorem t178985_ok : checkTreeNode 11 72 12 [2,5,0,1,0,8,11,4,6,3] [] [] t178985 = true := by
  dsimp only [t178985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204419_ok,t204420_ok,t204421_ok]
  decide +kernel
def t178984 : CertTree := (.advance 3 5 t204418)
theorem t178984_ok : checkTreeNode 11 72 12 [2,5,0,1,11,8,0,4,6,3] [] [] t178984 = true := by
  dsimp only [t178984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204418_ok]
  decide +kernel
def t178983 : CertTree := (.dual 4 [(1,p 0x111ce6162948),(1,p 0x1ce7162948)] [])
theorem t178983_ok : checkTreeNode 11 72 12 [2,5,11,1,0,8,0,4,6,3] [] [] t178983 = true := by
  decide +kernel
def t178982 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t178982_ok : checkTreeNode 11 72 12 [2,5,0,1,0,8,0,4,6,3] [11] [] t178982 = true := by
  decide +kernel
def t178981 : CertTree := (.conflictDup 3 5 8 10)
theorem t178981_ok : checkTreeNode 11 72 12 [2,5,0,1,11,8,6,4,9,3] [] [] t178981 = true := by
  decide +kernel
def t178980 : CertTree := (.conflictDup 2 4 8 10)
theorem t178980_ok : checkTreeNode 11 72 12 [2,5,11,1,0,8,6,4,9,3] [] [] t178980 = true := by
  decide +kernel
def t178979 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178979_ok : checkTreeNode 11 72 12 [2,5,0,1,0,8,6,4,9,3] [11] [] t178979 = true := by
  decide +kernel
def t178978 : CertTree := (.branch false t204415 [(2,t204416),(5,t204417)])
theorem t178978_ok : checkTreeNode 11 72 12 [2,5,0,1,8,0,6,4,11,3] [] [] t178978 = true := by
  dsimp only [t178978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204415_ok,t204416_ok,t204417_ok]
  decide +kernel
def t178977 : CertTree := (.branch false t204412 [(2,t204413),(8,t204414)])
theorem t178977_ok : checkTreeNode 11 72 12 [2,5,0,1,8,11,6,4,0,3] [] [] t178977 = true := by
  dsimp only [t178977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204412_ok,t204413_ok,t204414_ok]
  decide +kernel
def t178976 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t178976_ok : checkTreeNode 11 72 12 [2,5,11,1,8,0,6,4,0,3] [] [] t178976 = true := by
  decide +kernel
def t178975 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t178975_ok : checkTreeNode 11 72 12 [2,5,0,1,8,0,6,4,0,3] [11] [] t178975 = true := by
  decide +kernel
def t145174 : CertTree := (.conflictDup 5 7 7 10)
theorem t145174_ok : checkTreeNode 11 72 11 [2,0,0,1,6,10,5,4,8,3] [] [] t145174 = true := by
  decide +kernel
def t145173 : CertTree := (.conflictDup 2 4 8 10)
theorem t145173_ok : checkTreeNode 11 72 11 [2,0,10,1,6,0,5,4,8,3] [] [] t145173 = true := by
  decide +kernel
def t145172 : CertTree := (.conflictDup 0 2 7 9)
theorem t145172_ok : checkTreeNode 11 72 11 [2,10,0,1,6,0,5,4,8,3] [] [] t145172 = true := by
  decide +kernel
def t145171 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t145171_ok : checkTreeNode 11 72 11 [2,0,0,1,6,0,5,4,8,3] [10] [] t145171 = true := by
  decide +kernel
def t145170 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t145170_ok : checkTreeNode 11 72 11 [2,6,0,1,0,7,5,4,10,3] [] [] t145170 = true := by
  decide +kernel
def t145169 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t145169_ok : checkTreeNode 11 72 11 [2,6,0,1,10,7,5,4,0,3] [] [] t145169 = true := by
  decide +kernel
def t145168 : CertTree := (.conflictDup 1 3 5 8)
theorem t145168_ok : checkTreeNode 11 72 11 [2,6,10,1,0,7,5,4,0,3] [] [] t145168 = true := by
  decide +kernel
def t145167 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t145167_ok : checkTreeNode 11 72 11 [2,6,0,1,0,7,5,4,0,3] [10] [] t145167 = true := by
  decide +kernel
def t145166 : CertTree := (.branch false t178995 [(1,t178996),(4,t178997),(6,t178998)])
theorem t145166_ok : checkTreeNode 11 72 11 [2,0,7,1,0,5,0,4,6,3] [] [] t145166 = true := by
  dsimp only [t145166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178995_ok,t178996_ok,t178997_ok,t178998_ok]
  decide +kernel
def t145165 : CertTree := (.advance 6 8 t178994)
theorem t145165_ok : checkTreeNode 11 72 11 [2,8,0,1,5,0,7,4,9,3] [] [] t145165 = true := by
  dsimp only [t145165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178994_ok]
  decide +kernel
def t145164 : CertTree := (.advance 8 10 t178993)
theorem t145164_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,10,4,8,3] [] [] t145164 = true := by
  dsimp only [t145164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178993_ok]
  decide +kernel
def t145163 : CertTree := (.conflictDup 4 6 7 10)
theorem t145163_ok : checkTreeNode 11 72 11 [2,7,0,1,5,10,0,4,8,3] [] [] t145163 = true := by
  decide +kernel
def t145162 : CertTree := (.conflictDup 2 4 8 10)
theorem t145162_ok : checkTreeNode 11 72 11 [2,7,10,1,5,0,0,4,8,3] [] [] t145162 = true := by
  decide +kernel
def t145161 : CertTree := (.dual 10004 [(78,p 0x15549314498834618828c2),(310,p 0x154c731431882c418820c2),(620,p 0x154c631431882c418820c2),(310,p 0x1544631431882c418820c2),(232,p 0x1e68c628631020c6),(698,p 0x318c)] [])
theorem t145161_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,0,4,8,3] [10] [] t145161 = true := by
  decide +kernel
def t145160 : CertTree := (.branch false t178990 [(2,t178991),(5,t178992)])
theorem t145160_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,8,4,10,3] [] [] t145160 = true := by
  dsimp only [t145160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178990_ok,t178991_ok,t178992_ok]
  decide +kernel
def t145159 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t145159_ok : checkTreeNode 11 72 11 [2,7,0,1,5,10,8,4,0,3] [] [] t145159 = true := by
  decide +kernel
def t145158 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t145158_ok : checkTreeNode 11 72 11 [2,7,10,1,5,0,8,4,0,3] [] [] t145158 = true := by
  decide +kernel
def t145157 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145157_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,8,4,0,3] [10] [] t145157 = true := by
  decide +kernel
def t145156 : CertTree := (.conflictDup 4 6 8 10)
theorem t145156_ok : checkTreeNode 11 72 11 [2,7,0,1,5,8,0,4,10,3] [] [] t145156 = true := by
  decide +kernel
def t145155 : CertTree := (.conflictDup 3 6 6 8)
theorem t145155_ok : checkTreeNode 11 72 11 [2,7,0,1,5,8,10,4,0,3] [] [] t145155 = true := by
  decide +kernel
def t145154 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t145154_ok : checkTreeNode 11 72 11 [2,7,10,1,5,8,0,4,0,3] [] [] t145154 = true := by
  decide +kernel
def t145153 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145153_ok : checkTreeNode 11 72 11 [2,7,0,1,5,8,0,4,0,3] [10] [] t145153 = true := by
  decide +kernel
def t145152 : CertTree := (.branch false t178986 [(2,t178987),(4,t178988),(5,t178989)])
theorem t145152_ok : checkTreeNode 11 72 11 [2,5,0,1,0,0,8,4,6,3] [] [] t145152 = true := by
  dsimp only [t145152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178986_ok,t178987_ok,t178988_ok,t178989_ok]
  decide +kernel
def t145151 : CertTree := (.branch false t178982 [(2,t178983),(4,t178984),(6,t178985)])
theorem t145151_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,0,4,6,3] [] [] t145151 = true := by
  dsimp only [t145151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178982_ok,t178983_ok,t178984_ok,t178985_ok]
  decide +kernel
def t145150 : CertTree := (.branch false t178979 [(2,t178980),(4,t178981)])
theorem t145150_ok : checkTreeNode 11 72 11 [2,5,0,1,0,8,6,4,9,3] [] [] t145150 = true := by
  dsimp only [t145150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178979_ok,t178980_ok,t178981_ok]
  decide +kernel
def t145149 : CertTree := (.branch false t178975 [(2,t178976),(5,t178977),(8,t178978)])
theorem t145149_ok : checkTreeNode 11 72 11 [2,5,0,1,8,0,6,4,0,3] [] [] t145149 = true := by
  dsimp only [t145149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178975_ok,t178976_ok,t178977_ok,t178978_ok]
  decide +kernel
def t145148 : CertTree := (.conflictDup 4 6 7 9)
theorem t145148_ok : checkTreeNode 11 72 11 [2,5,0,1,8,6,0,4,10,3] [] [] t145148 = true := by
  decide +kernel
def t145147 : CertTree := (.conflictDup 4 6 6 8)
theorem t145147_ok : checkTreeNode 11 72 11 [2,5,0,1,8,6,10,4,0,3] [] [] t145147 = true := by
  decide +kernel
def t145146 : CertTree := (.conflictDup 1 3 3 6)
theorem t145146_ok : checkTreeNode 11 72 11 [2,5,10,1,8,6,0,4,0,3] [] [] t145146 = true := by
  decide +kernel
def t145145 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t145145_ok : checkTreeNode 11 72 11 [2,5,0,1,8,6,0,4,0,3] [10] [] t145145 = true := by
  decide +kernel
def t105926 : CertTree := (.branch false t145171 [(1,t145172),(2,t145173),(5,t145174)])
theorem t105926_ok : checkTreeNode 11 72 10 [2,0,0,1,6,0,5,4,8,3] [] [] t105926 = true := by
  dsimp only [t105926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145171_ok,t145172_ok,t145173_ok,t145174_ok]
  decide +kernel
def t105925 : CertTree := (.branch false t145167 [(2,t145168),(4,t145169),(8,t145170)])
theorem t105925_ok : checkTreeNode 11 72 10 [2,6,0,1,0,7,5,4,0,3] [] [] t105925 = true := by
  dsimp only [t105925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145167_ok,t145168_ok,t145169_ok,t145170_ok]
  decide +kernel
def t105924 : CertTree := (.advance 7 9 t145166)
theorem t105924_ok : checkTreeNode 11 72 10 [2,0,7,1,0,5,0,4,6,3] [] [] t105924 = true := by
  dsimp only [t105924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145166_ok]
  decide +kernel
def t105923 : CertTree := (.conflictDup 3 6 8 10)
theorem t105923_ok : checkTreeNode 11 72 10 [2,8,0,1,6,5,0,4,9,3] [] [] t105923 = true := by
  decide +kernel
def t105922 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t105922_ok : checkTreeNode 11 72 10 [2,8,0,1,6,5,9,4,0,3] [] [] t105922 = true := by
  decide +kernel
def t105921 : CertTree := (.conflictDup 0 2 2 4)
theorem t105921_ok : checkTreeNode 11 72 10 [2,8,9,1,6,5,0,4,0,3] [] [] t105921 = true := by
  decide +kernel
def t105920 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t105920_ok : checkTreeNode 11 72 10 [2,8,0,1,6,5,0,4,0,3] [9] [] t105920 = true := by
  decide +kernel
def t105919 : CertTree := (.conflictDup 5 7 7 10)
theorem t105919_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,9,4,7,3] [] [] t105919 = true := by
  decide +kernel
def t105918 : CertTree := (.conflictDup 3 5 8 10)
theorem t105918_ok : checkTreeNode 11 72 10 [2,6,0,1,9,5,0,4,7,3] [] [] t105918 = true := by
  decide +kernel
def t105917 : CertTree := (.conflictDup 2 4 8 10)
theorem t105917_ok : checkTreeNode 11 72 10 [2,6,9,1,0,5,0,4,7,3] [] [] t105917 = true := by
  decide +kernel
def t105916 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t105916_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,0,4,7,3] [9] [] t105916 = true := by
  decide +kernel
def t105915 : CertTree := (.conflictDup 5 7 8 10)
theorem t105915_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,7,4,9,3] [] [] t105915 = true := by
  decide +kernel
def t105914 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t105914_ok : checkTreeNode 11 72 10 [2,6,0,1,9,5,7,4,0,3] [] [] t105914 = true := by
  decide +kernel
def t105913 : CertTree := (.conflictDup 1 4 5 8)
theorem t105913_ok : checkTreeNode 11 72 10 [2,6,9,1,0,5,7,4,0,3] [] [] t105913 = true := by
  decide +kernel
def t105912 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105912_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,7,4,0,3] [9] [] t105912 = true := by
  decide +kernel
def t105911 : CertTree := (.conflictDup 4 6 7 10)
theorem t105911_ok : checkTreeNode 11 72 10 [2,0,0,1,5,9,8,4,7,3] [] [] t105911 = true := by
  decide +kernel
def t105910 : CertTree := (.conflictDup 2 4 8 10)
theorem t105910_ok : checkTreeNode 11 72 10 [2,0,9,1,5,0,8,4,7,3] [] [] t105910 = true := by
  decide +kernel
def t105909 : CertTree := (.conflictDup 0 2 7 9)
theorem t105909_ok : checkTreeNode 11 72 10 [2,9,0,1,5,0,8,4,7,3] [] [] t105909 = true := by
  decide +kernel
def t105908 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t105908_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,8,4,7,3] [9] [] t105908 = true := by
  decide +kernel
def t105907 : CertTree := (.advance 0 2 t145165)
theorem t105907_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,7,4,9,3] [] [] t105907 = true := by
  dsimp only [t105907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145165_ok]
  decide +kernel
def t105906 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e2c418820c2),(455,p 0x54a4a0524e24418818c2),(454,p 0x2a52501c318818c2)] [])
theorem t105906_ok : checkTreeNode 11 72 10 [2,8,0,1,5,9,7,4,0,3] [] [] t105906 = true := by
  decide +kernel
def t105905 : CertTree := (.conflictDup 0 2 2 4)
theorem t105905_ok : checkTreeNode 11 72 10 [2,8,9,1,5,0,7,4,0,3] [] [] t105905 = true := by
  decide +kernel
def t105904 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t105904_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,7,4,0,3] [9] [] t105904 = true := by
  decide +kernel
def t105903 : CertTree := (.conflictDup 4 6 8 10)
theorem t105903_ok : checkTreeNode 11 72 10 [2,8,0,1,5,7,0,4,9,3] [] [] t105903 = true := by
  decide +kernel
def t105902 : CertTree := (.conflictDup 3 6 6 8)
theorem t105902_ok : checkTreeNode 11 72 10 [2,8,0,1,5,7,9,4,0,3] [] [] t105902 = true := by
  decide +kernel
def t105901 : CertTree := (.conflictDup 0 2 2 4)
theorem t105901_ok : checkTreeNode 11 72 10 [2,8,9,1,5,7,0,4,0,3] [] [] t105901 = true := by
  decide +kernel
def t105900 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t105900_ok : checkTreeNode 11 72 10 [2,8,0,1,5,7,0,4,0,3] [9] [] t105900 = true := by
  decide +kernel
def t105899 : CertTree := (.branch false t145161 [(2,t145162),(5,t145163),(6,t145164)])
theorem t105899_ok : checkTreeNode 11 72 10 [2,7,0,1,5,0,0,4,8,3] [] [] t105899 = true := by
  dsimp only [t105899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145161_ok,t145162_ok,t145163_ok,t145164_ok]
  decide +kernel
def t105898 : CertTree := (.branch false t145157 [(2,t145158),(5,t145159),(8,t145160)])
theorem t105898_ok : checkTreeNode 11 72 10 [2,7,0,1,5,0,8,4,0,3] [] [] t105898 = true := by
  dsimp only [t105898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145157_ok,t145158_ok,t145159_ok,t145160_ok]
  decide +kernel
def t105897 : CertTree := (.branch false t145153 [(2,t145154),(6,t145155),(8,t145156)])
theorem t105897_ok : checkTreeNode 11 72 10 [2,7,0,1,5,8,0,4,0,3] [] [] t105897 = true := by
  dsimp only [t105897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145153_ok,t145154_ok,t145155_ok,t145156_ok]
  decide +kernel
def t105896 : CertTree := (.advance 7 9 t145152)
theorem t105896_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,8,4,6,3] [] [] t105896 = true := by
  dsimp only [t105896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145152_ok]
  decide +kernel
def t105895 : CertTree := (.advance 7 9 t145151)
theorem t105895_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,0,4,6,3] [] [] t105895 = true := by
  dsimp only [t105895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145151_ok]
  decide +kernel
def t105894 : CertTree := (.conflictDup 5 7 7 10)
theorem t105894_ok : checkTreeNode 11 72 10 [2,5,0,1,0,9,6,4,8,3] [] [] t105894 = true := by
  decide +kernel
def t105893 : CertTree := (.conflictDup 3 5 6 8)
theorem t105893_ok : checkTreeNode 11 72 10 [2,5,0,1,9,0,6,4,8,3] [] [] t105893 = true := by
  decide +kernel
def t105892 : CertTree := (.conflictDup 1 4 7 10)
theorem t105892_ok : checkTreeNode 11 72 10 [2,5,9,1,0,0,6,4,8,3] [] [] t105892 = true := by
  decide +kernel
def t105891 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105891_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,6,4,8,3] [9] [] t105891 = true := by
  decide +kernel
def t105890 : CertTree := (.advance 6 8 t145150)
theorem t105890_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,6,4,9,3] [] [] t105890 = true := by
  dsimp only [t105890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145150_ok]
  decide +kernel
def t105889 : CertTree := (.conflictDup 3 5 6 8)
theorem t105889_ok : checkTreeNode 11 72 10 [2,5,0,1,9,8,6,4,0,3] [] [] t105889 = true := by
  decide +kernel
def t105888 : CertTree := (.conflictDup 2 4 6 8)
theorem t105888_ok : checkTreeNode 11 72 10 [2,5,9,1,0,8,6,4,0,3] [] [] t105888 = true := by
  decide +kernel
def t105887 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105887_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,6,4,0,3] [9] [] t105887 = true := by
  decide +kernel
def t105886 : CertTree := (.advance 6 8 t145149)
theorem t105886_ok : checkTreeNode 11 72 10 [2,5,0,1,8,0,6,4,0,3] [] [] t105886 = true := by
  dsimp only [t105886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145149_ok]
  decide +kernel
def t105885 : CertTree := (.conflictDup 5 7 7 10)
theorem t105885_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,9,4,8,3] [] [] t105885 = true := by
  decide +kernel
def t105884 : CertTree := (.conflictDup 4 6 7 10)
theorem t105884_ok : checkTreeNode 11 72 10 [2,5,0,1,9,6,0,4,8,3] [] [] t105884 = true := by
  decide +kernel
def t105883 : CertTree := (.conflictDup 1 4 7 10)
theorem t105883_ok : checkTreeNode 11 72 10 [2,5,9,1,0,6,0,4,8,3] [] [] t105883 = true := by
  decide +kernel
def t105882 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t105882_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,0,4,8,3] [9] [] t105882 = true := by
  decide +kernel
def t105881 : CertTree := (.conflictDup 6 8 8 10)
theorem t105881_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,8,4,9,3] [] [] t105881 = true := by
  decide +kernel
def t105880 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c2c518820c2),(556,p 0x54a4a0524e24418820c2)] [])
theorem t105880_ok : checkTreeNode 11 72 10 [2,5,0,1,9,6,8,4,0,3] [] [] t105880 = true := by
  decide +kernel
def t105879 : CertTree := (.conflictDup 1 3 5 7)
theorem t105879_ok : checkTreeNode 11 72 10 [2,5,9,1,0,6,8,4,0,3] [] [] t105879 = true := by
  decide +kernel
def t105878 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105878_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,8,4,0,3] [9] [] t105878 = true := by
  decide +kernel
def t105877 : CertTree := (.branch false t145145 [(2,t145146),(6,t145147),(8,t145148)])
theorem t105877_ok : checkTreeNode 11 72 10 [2,5,0,1,8,6,0,4,0,3] [] [] t105877 = true := by
  dsimp only [t105877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145145_ok,t145146_ok,t145147_ok,t145148_ok]
  decide +kernel
def t66798 : CertTree := (.advance 6 8 t105926)
theorem t66798_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,5,4,8,3] [] [] t66798 = true := by
  dsimp only [t66798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105926_ok]
  decide +kernel
def t66797 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t66797_ok : checkTreeNode 11 72 9 [2,0,0,1,6,8,5,4,0,3] [] [] t66797 = true := by
  decide +kernel
def t66796 : CertTree := (.conflictDup 2 4 6 8)
theorem t66796_ok : checkTreeNode 11 72 9 [2,0,8,1,6,0,5,4,0,3] [] [] t66796 = true := by
  decide +kernel
def t66795 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t66795_ok : checkTreeNode 11 72 9 [2,8,0,1,6,0,5,4,0,3] [] [] t66795 = true := by
  decide +kernel
def t66794 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t66794_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,5,4,0,3] [8] [] t66794 = true := by
  decide +kernel
def t66793 : CertTree := (.advance 6 8 t105925)
theorem t66793_ok : checkTreeNode 11 72 9 [2,6,0,1,0,7,5,4,0,3] [] [] t66793 = true := by
  dsimp only [t66793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105925_ok]
  decide +kernel
def t66792 : CertTree := (.advance 8 10 t105924)
theorem t66792_ok : checkTreeNode 11 72 9 [2,0,7,1,0,5,0,4,6,3] [] [] t66792 = true := by
  dsimp only [t66792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105924_ok]
  decide +kernel
def t66791 : CertTree := (.conflictDup 5 7 8 10)
theorem t66791_ok : checkTreeNode 11 72 9 [2,7,0,1,0,5,6,4,8,3] [] [] t66791 = true := by
  decide +kernel
def t66790 : CertTree := (.conflictDup 0 2 3 5)
theorem t66790_ok : checkTreeNode 11 72 9 [2,7,0,1,8,5,6,4,0,3] [] [] t66790 = true := by
  decide +kernel
def t66789 : CertTree := (.conflictDup 1 3 5 8)
theorem t66789_ok : checkTreeNode 11 72 9 [2,7,8,1,0,5,6,4,0,3] [] [] t66789 = true := by
  decide +kernel
def t66788 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t66788_ok : checkTreeNode 11 72 9 [2,7,0,1,0,5,6,4,0,3] [8] [] t66788 = true := by
  decide +kernel
def t66787 : CertTree := (.conflictDup 4 6 8 10)
theorem t66787_ok : checkTreeNode 11 72 9 [2,0,0,1,6,5,0,4,8,3] [] [] t66787 = true := by
  decide +kernel
def t66786 : CertTree := (.conflictDup 3 6 6 8)
theorem t66786_ok : checkTreeNode 11 72 9 [2,0,0,1,6,5,8,4,0,3] [] [] t66786 = true := by
  decide +kernel
def t66785 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t66785_ok : checkTreeNode 11 72 9 [2,0,8,1,6,5,0,4,0,3] [] [] t66785 = true := by
  decide +kernel
def t66784 : CertTree := (.branch false t105920 [(2,t105921),(6,t105922),(8,t105923)])
theorem t66784_ok : checkTreeNode 11 72 9 [2,8,0,1,6,5,0,4,0,3] [] [] t66784 = true := by
  dsimp only [t66784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105920_ok,t105921_ok,t105922_ok,t105923_ok]
  decide +kernel
def t66783 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t66783_ok : checkTreeNode 11 72 9 [2,0,0,1,6,5,0,4,0,3] [8] [] t66783 = true := by
  decide +kernel
def t66782 : CertTree := (.branch false t105916 [(2,t105917),(4,t105918),(6,t105919)])
theorem t66782_ok : checkTreeNode 11 72 9 [2,6,0,1,0,5,0,4,7,3] [] [] t66782 = true := by
  dsimp only [t66782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105916_ok,t105917_ok,t105918_ok,t105919_ok]
  decide +kernel
def t66781 : CertTree := (.branch false t105912 [(2,t105913),(4,t105914),(8,t105915)])
theorem t66781_ok : checkTreeNode 11 72 9 [2,6,0,1,0,5,7,4,0,3] [] [] t66781 = true := by
  dsimp only [t66781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105912_ok,t105913_ok,t105914_ok,t105915_ok]
  decide +kernel
def t66780 : CertTree := (.branch false t105908 [(1,t105909),(2,t105910),(5,t105911)])
theorem t66780_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,8,4,7,3] [] [] t66780 = true := by
  dsimp only [t66780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105908_ok,t105909_ok,t105910_ok,t105911_ok]
  decide +kernel
def t66779 : CertTree := (.conflictDup 3 6 7 10)
theorem t66779_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,0,4,7,3] [] [] t66779 = true := by
  decide +kernel
def t66778 : CertTree := (.conflictDup 2 5 7 10)
theorem t66778_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,0,4,7,3] [] [] t66778 = true := by
  decide +kernel
def t66777 : CertTree := (.conflictDup 0 2 8 10)
theorem t66777_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,0,4,7,3] [] [] t66777 = true := by
  decide +kernel
def t66776 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t66776_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,0,4,7,3] [8] [] t66776 = true := by
  decide +kernel
def t66775 : CertTree := (.conflictDup 6 8 8 10)
theorem t66775_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,7,4,8,3] [] [] t66775 = true := by
  decide +kernel
def t66774 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t66774_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,7,4,0,3] [] [] t66774 = true := by
  decide +kernel
def t66773 : CertTree := (.dual 10000 [(769,p 0x54a4a0524e448314418818c3162882),(385,p 0x2a525029271e318a18c4122082),(769,p 0x2a525018c60a1082)] [])
theorem t66773_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,7,4,0,3] [] [] t66773 = true := by
  decide +kernel
def t66772 : CertTree := (.branch false t105904 [(2,t105905),(5,t105906),(8,t105907)])
theorem t66772_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,7,4,0,3] [] [] t66772 = true := by
  dsimp only [t66772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105904_ok,t105905_ok,t105906_ok,t105907_ok]
  decide +kernel
def t66771 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t66771_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,7,4,0,3] [8] [] t66771 = true := by
  decide +kernel
def t66770 : CertTree := (.conflictDup 4 6 7 9)
theorem t66770_ok : checkTreeNode 11 72 9 [2,0,0,1,5,7,0,4,8,3] [] [] t66770 = true := by
  decide +kernel
def t66769 : CertTree := (.conflictDup 4 6 6 8)
theorem t66769_ok : checkTreeNode 11 72 9 [2,0,0,1,5,7,8,4,0,3] [] [] t66769 = true := by
  decide +kernel
def t66768 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t66768_ok : checkTreeNode 11 72 9 [2,0,8,1,5,7,0,4,0,3] [] [] t66768 = true := by
  decide +kernel
def t66767 : CertTree := (.branch false t105900 [(2,t105901),(6,t105902),(8,t105903)])
theorem t66767_ok : checkTreeNode 11 72 9 [2,8,0,1,5,7,0,4,0,3] [] [] t66767 = true := by
  dsimp only [t66767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105900_ok,t105901_ok,t105902_ok,t105903_ok]
  decide +kernel
def t66766 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t66766_ok : checkTreeNode 11 72 9 [2,0,0,1,5,7,0,4,0,3] [8] [] t66766 = true := by
  decide +kernel
def t66765 : CertTree := (.advance 0 2 t105899)
theorem t66765_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,0,4,8,3] [] [] t66765 = true := by
  dsimp only [t66765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105899_ok]
  decide +kernel
def t66764 : CertTree := (.advance 0 2 t105898)
theorem t66764_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,8,4,0,3] [] [] t66764 = true := by
  dsimp only [t66764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105898_ok]
  decide +kernel
def t66763 : CertTree := (.advance 0 2 t105897)
theorem t66763_ok : checkTreeNode 11 72 9 [2,7,0,1,5,8,0,4,0,3] [] [] t66763 = true := by
  dsimp only [t66763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105897_ok]
  decide +kernel
def t66762 : CertTree := (.conflictDup 0 2 2 4)
theorem t66762_ok : checkTreeNode 11 72 9 [2,7,8,1,5,0,0,4,0,3] [] [] t66762 = true := by
  decide +kernel
def t66761 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t66761_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,0,4,0,3] [8] [] t66761 = true := by
  decide +kernel
def t66760 : CertTree := (.advance 8 10 t105896)
theorem t66760_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,8,4,6,3] [] [] t66760 = true := by
  dsimp only [t66760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105896_ok]
  decide +kernel
def t66759 : CertTree := (.advance 8 10 t105895)
theorem t66759_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,0,4,6,3] [] [] t66759 = true := by
  dsimp only [t66759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105895_ok]
  decide +kernel
def t66758 : CertTree := (.conflictDup 3 5 8 10)
theorem t66758_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,0,4,6,3] [] [] t66758 = true := by
  decide +kernel
def t66757 : CertTree := (.conflictDup 2 4 8 10)
theorem t66757_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,0,4,6,3] [] [] t66757 = true := by
  decide +kernel
def t66756 : CertTree := (.dual 5 [(1,p 0x2279a294824418818c2),(2,p 0x79a294a)] [])
theorem t66756_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,0,4,6,3] [8] [] t66756 = true := by
  decide +kernel
def t66755 : CertTree := (.branch false t105891 [(2,t105892),(4,t105893),(5,t105894)])
theorem t66755_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,6,4,8,3] [] [] t66755 = true := by
  dsimp only [t66755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105891_ok,t105892_ok,t105893_ok,t105894_ok]
  decide +kernel
def t66754 : CertTree := (.branch false t105887 [(2,t105888),(4,t105889),(8,t105890)])
theorem t66754_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,6,4,0,3] [] [] t66754 = true := by
  dsimp only [t66754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105887_ok,t105888_ok,t105889_ok,t105890_ok]
  decide +kernel
def t66753 : CertTree := (.advance 3 5 t105886)
theorem t66753_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,6,4,0,3] [] [] t66753 = true := by
  dsimp only [t66753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105886_ok]
  decide +kernel
def t66752 : CertTree := (.dual 10000 [(3333,p 0xa92940f2c52902946),(3334,p 0x318c)] [])
theorem t66752_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,6,4,0,3] [] [] t66752 = true := by
  decide +kernel
def t66751 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66751_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,6,4,0,3] [8] [] t66751 = true := by
  decide +kernel
def t66750 : CertTree := (.branch false t105882 [(2,t105883),(4,t105884),(6,t105885)])
theorem t66750_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,0,4,8,3] [] [] t66750 = true := by
  dsimp only [t66750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105882_ok,t105883_ok,t105884_ok,t105885_ok]
  decide +kernel
def t66749 : CertTree := (.branch false t105878 [(2,t105879),(4,t105880),(8,t105881)])
theorem t66749_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,8,4,0,3] [] [] t66749 = true := by
  dsimp only [t66749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105878_ok,t105879_ok,t105880_ok,t105881_ok]
  decide +kernel
def t66748 : CertTree := (.advance 3 5 t105877)
theorem t66748_ok : checkTreeNode 11 72 9 [2,5,0,1,8,6,0,4,0,3] [] [] t66748 = true := by
  dsimp only [t66748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105877_ok]
  decide +kernel
def t66747 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66747_ok : checkTreeNode 11 72 9 [2,5,8,1,0,6,0,4,0,3] [] [] t66747 = true := by
  decide +kernel
def t66746 : CertTree := (.dual 11 [(1,p 0xa94941520e61e314824418820c2),(1,p 0xa94941120e61a314824418818c2),(1,p 0x94a4294a)] [])
theorem t66746_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,0,4,0,3] [8] [] t66746 = true := by
  decide +kernel
def t35430 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t35430_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,7,4,5,3] [] [] t35430 = true := by
  decide +kernel
def t35429 : CertTree := (.conflictDup 3 5 8 10)
theorem t35429_ok : checkTreeNode 11 72 8 [2,0,0,1,7,6,0,4,5,3] [] [] t35429 = true := by
  decide +kernel
def t35428 : CertTree := (.conflictDup 2 4 8 10)
theorem t35428_ok : checkTreeNode 11 72 8 [2,0,7,1,0,6,0,4,5,3] [] [] t35428 = true := by
  decide +kernel
def t35427 : CertTree := (.conflictDup 0 2 7 9)
theorem t35427_ok : checkTreeNode 11 72 8 [2,7,0,1,0,6,0,4,5,3] [] [] t35427 = true := by
  decide +kernel
def t35426 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35426_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,0,4,5,3] [7] [] t35426 = true := by
  decide +kernel
def t35425 : CertTree := (.conflictDup 5 7 7 9)
theorem t35425_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,5,4,7,3] [] [] t35425 = true := by
  decide +kernel
def t35424 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t35424_ok : checkTreeNode 11 72 8 [2,0,0,1,7,6,5,4,0,3] [] [] t35424 = true := by
  decide +kernel
def t35423 : CertTree := (.dual 10004 [(556,p 0x54a4a0524e292622414818a3122082),(1111,p 0x15292812938d18a4122082)] [])
theorem t35423_ok : checkTreeNode 11 72 8 [2,0,7,1,0,6,5,4,0,3] [] [] t35423 = true := by
  decide +kernel
def t35422 : CertTree := (.conflictDup 0 2 6 8)
theorem t35422_ok : checkTreeNode 11 72 8 [2,7,0,1,0,6,5,4,0,3] [] [] t35422 = true := by
  decide +kernel
def t35421 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t35421_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,5,4,0,3] [7] [] t35421 = true := by
  decide +kernel
def t35420 : CertTree := (.branch false t66794 [(1,t66795),(2,t66796),(5,t66797),(8,t66798)])
theorem t35420_ok : checkTreeNode 11 72 8 [2,0,0,1,6,0,5,4,0,3] [] [] t35420 = true := by
  dsimp only [t35420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66794_ok,t66795_ok,t66796_ok,t66797_ok,t66798_ok]
  decide +kernel
def t35419 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t35419_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,5,4,7,3] [] [] t35419 = true := by
  decide +kernel
def t35418 : CertTree := (.advance 0 2 t66793)
theorem t35418_ok : checkTreeNode 11 72 8 [2,6,0,1,0,7,5,4,0,3] [] [] t35418 = true := by
  dsimp only [t35418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66793_ok]
  decide +kernel
def t35417 : CertTree := (.conflictDup 0 2 3 5)
theorem t35417_ok : checkTreeNode 11 72 8 [2,6,0,1,7,0,5,4,0,3] [] [] t35417 = true := by
  decide +kernel
def t35416 : CertTree := (.conflictDup 0 2 2 4)
theorem t35416_ok : checkTreeNode 11 72 8 [2,6,7,1,0,0,5,4,0,3] [] [] t35416 = true := by
  decide +kernel
def t35415 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t35415_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,5,4,0,3] [7] [] t35415 = true := by
  decide +kernel
def t35414 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t35414_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,7,4,6,3] [] [] t35414 = true := by
  decide +kernel
def t35413 : CertTree := (.conflictDup 3 6 7 10)
theorem t35413_ok : checkTreeNode 11 72 8 [2,0,0,1,7,5,0,4,6,3] [] [] t35413 = true := by
  decide +kernel
def t35412 : CertTree := (.advance 2 4 t66792)
theorem t35412_ok : checkTreeNode 11 72 8 [2,0,7,1,0,5,0,4,6,3] [] [] t35412 = true := by
  dsimp only [t35412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66792_ok]
  decide +kernel
def t35411 : CertTree := (.conflictDup 0 2 8 10)
theorem t35411_ok : checkTreeNode 11 72 8 [2,7,0,1,0,5,0,4,6,3] [] [] t35411 = true := by
  decide +kernel
def t35410 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35410_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,0,4,6,3] [7] [] t35410 = true := by
  decide +kernel
def t35409 : CertTree := (.conflictDup 6 8 8 10)
theorem t35409_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,6,4,7,3] [] [] t35409 = true := by
  decide +kernel
def t35408 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t35408_ok : checkTreeNode 11 72 8 [2,0,0,1,7,5,6,4,0,3] [] [] t35408 = true := by
  decide +kernel
def t35407 : CertTree := (.dual 10004 [(556,p 0x54a4a0524e292622414818a3122082),(1111,p 0x15292812938d18a4122082)] [])
theorem t35407_ok : checkTreeNode 11 72 8 [2,0,7,1,0,5,6,4,0,3] [] [] t35407 = true := by
  decide +kernel
def t35406 : CertTree := (.branch false t66788 [(2,t66789),(4,t66790),(8,t66791)])
theorem t35406_ok : checkTreeNode 11 72 8 [2,7,0,1,0,5,6,4,0,3] [] [] t35406 = true := by
  dsimp only [t35406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66788_ok,t66789_ok,t66790_ok,t66791_ok]
  decide +kernel
def t35405 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t35405_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,6,4,0,3] [7] [] t35405 = true := by
  decide +kernel
def t35404 : CertTree := (.branch false t66783 [(1,t66784),(2,t66785),(6,t66786),(8,t66787)])
theorem t35404_ok : checkTreeNode 11 72 8 [2,0,0,1,6,5,0,4,0,3] [] [] t35404 = true := by
  dsimp only [t35404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66783_ok,t66784_ok,t66785_ok,t66786_ok,t66787_ok]
  decide +kernel
def t35403 : CertTree := (.advance 0 2 t66782)
theorem t35403_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,0,4,7,3] [] [] t35403 = true := by
  dsimp only [t35403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66782_ok]
  decide +kernel
def t35402 : CertTree := (.advance 0 2 t66781)
theorem t35402_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,7,4,0,3] [] [] t35402 = true := by
  dsimp only [t35402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66781_ok]
  decide +kernel
def t35401 : CertTree := (.conflictDup 0 2 3 5)
theorem t35401_ok : checkTreeNode 11 72 8 [2,6,0,1,7,5,0,4,0,3] [] [] t35401 = true := by
  decide +kernel
def t35400 : CertTree := (.conflictDup 0 2 2 4)
theorem t35400_ok : checkTreeNode 11 72 8 [2,6,7,1,0,5,0,4,0,3] [] [] t35400 = true := by
  decide +kernel
def t35399 : CertTree := (.dual 10001 [(1250,p 0xa94941520e61e31482c418820c2),(417,p 0xa94940f1ce61a29481c318818c2),(416,p 0x14948739c294a)] [])
theorem t35399_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,0,4,0,3] [7] [] t35399 = true := by
  decide +kernel
def t35398 : CertTree := (.branch false t66776 [(1,t66777),(2,t66778),(5,t66779),(6,t66780)])
theorem t35398_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,0,4,7,3] [] [] t35398 = true := by
  dsimp only [t35398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66776_ok,t66777_ok,t66778_ok,t66779_ok,t66780_ok]
  decide +kernel
def t35397 : CertTree := (.branch false t66771 [(1,t66772),(2,t66773),(5,t66774),(8,t66775)])
theorem t35397_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,7,4,0,3] [] [] t35397 = true := by
  dsimp only [t35397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66771_ok,t66772_ok,t66773_ok,t66774_ok,t66775_ok]
  decide +kernel
def t35396 : CertTree := (.branch false t66766 [(1,t66767),(2,t66768),(6,t66769),(8,t66770)])
theorem t35396_ok : checkTreeNode 11 72 8 [2,0,0,1,5,7,0,4,0,3] [] [] t35396 = true := by
  dsimp only [t35396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66766_ok,t66767_ok,t66768_ok,t66769_ok,t66770_ok]
  decide +kernel
def t35395 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t35395_ok : checkTreeNode 11 72 8 [2,0,7,1,5,0,0,4,0,3] [] [] t35395 = true := by
  decide +kernel
def t35394 : CertTree := (.branch false t66761 [(2,t66762),(5,t66763),(6,t66764),(8,t66765)])
theorem t35394_ok : checkTreeNode 11 72 8 [2,7,0,1,5,0,0,4,0,3] [] [] t35394 = true := by
  dsimp only [t35394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66761_ok,t66762_ok,t66763_ok,t66764_ok,t66765_ok]
  decide +kernel
def t35393 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t35393_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,0,4,0,3] [7] [] t35393 = true := by
  decide +kernel
def t35392 : CertTree := (.branch false t66756 [(2,t66757),(4,t66758),(5,t66759),(6,t66760)])
theorem t35392_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,0,4,6,3] [] [] t35392 = true := by
  dsimp only [t35392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66756_ok,t66757_ok,t66758_ok,t66759_ok,t66760_ok]
  decide +kernel
def t35391 : CertTree := (.branch false t66751 [(2,t66752),(4,t66753),(5,t66754),(8,t66755)])
theorem t35391_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,6,4,0,3] [] [] t35391 = true := by
  dsimp only [t35391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66751_ok,t66752_ok,t66753_ok,t66754_ok,t66755_ok]
  decide +kernel
def t35390 : CertTree := (.branch false t66746 [(2,t66747),(4,t66748),(6,t66749),(8,t66750)])
theorem t35390_ok : checkTreeNode 11 72 8 [2,5,0,1,0,6,0,4,0,3] [] [] t35390 = true := by
  dsimp only [t35390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66746_ok,t66747_ok,t66748_ok,t66749_ok,t66750_ok]
  decide +kernel
def t15927 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t15927_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,6,4,5,3] [] [] t15927 = true := by
  decide +kernel
def t15926 : CertTree := (.branch false t35426 [(1,t35427),(2,t35428),(4,t35429),(6,t35430)])
theorem t15926_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,0,4,5,3] [] [] t15926 = true := by
  dsimp only [t15926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35426_ok,t35427_ok,t35428_ok,t35429_ok,t35430_ok]
  decide +kernel
def t15925 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t15925_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,0,4,5,3] [] [] t15925 = true := by
  decide +kernel
def t15924 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t15924_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,0,4,5,3] [] [] t15924 = true := by
  decide +kernel
def t15923 : CertTree := (.conflictDup 0 2 8 10)
theorem t15923_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,0,4,5,3] [] [] t15923 = true := by
  decide +kernel
def t15922 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15922_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,0,4,5,3] [6] [] t15922 = true := by
  decide +kernel
def t15921 : CertTree := (.conflictDup 6 8 8 10)
theorem t15921_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,5,4,6,3] [] [] t15921 = true := by
  decide +kernel
def t15920 : CertTree := (.branch false t35421 [(1,t35422),(2,t35423),(4,t35424),(8,t35425)])
theorem t15920_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,5,4,0,3] [] [] t15920 = true := by
  dsimp only [t15920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35421_ok,t35422_ok,t35423_ok,t35424_ok,t35425_ok]
  decide +kernel
def t15919 : CertTree := (.advance 3 5 t35420)
theorem t15919_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,5,4,0,3] [] [] t15919 = true := by
  dsimp only [t15919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35420_ok]
  decide +kernel
def t15918 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t15918_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,5,4,0,3] [] [] t15918 = true := by
  decide +kernel
def t15917 : CertTree := (.branch false t35415 [(2,t35416),(4,t35417),(5,t35418),(8,t35419)])
theorem t15917_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,5,4,0,3] [] [] t15917 = true := by
  dsimp only [t15917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35415_ok,t35416_ok,t35417_ok,t35418_ok,t35419_ok]
  decide +kernel
def t15916 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t15916_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,5,4,0,3] [6] [] t15916 = true := by
  decide +kernel
def t15915 : CertTree := (.branch false t35410 [(1,t35411),(2,t35412),(4,t35413),(6,t35414)])
theorem t15915_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,4,6,3] [] [] t15915 = true := by
  dsimp only [t15915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35410_ok,t35411_ok,t35412_ok,t35413_ok,t35414_ok]
  decide +kernel
def t15914 : CertTree := (.branch false t35405 [(1,t35406),(2,t35407),(4,t35408),(8,t35409)])
theorem t15914_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,6,4,0,3] [] [] t15914 = true := by
  dsimp only [t15914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35405_ok,t35406_ok,t35407_ok,t35408_ok,t35409_ok]
  decide +kernel
def t15913 : CertTree := (.advance 3 5 t35404)
theorem t15913_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,0,4,0,3] [] [] t15913 = true := by
  dsimp only [t15913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35404_ok]
  decide +kernel
def t15912 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15912_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,0,4,0,3] [] [] t15912 = true := by
  decide +kernel
def t15911 : CertTree := (.branch false t35399 [(2,t35400),(4,t35401),(6,t35402),(8,t35403)])
theorem t15911_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,0,4,0,3] [] [] t15911 = true := by
  dsimp only [t15911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35399_ok,t35400_ok,t35401_ok,t35402_ok,t35403_ok]
  decide +kernel
def t15910 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t15910_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,4,0,3] [6] [] t15910 = true := by
  decide +kernel
def t15909 : CertTree := (.branch false t35393 [(1,t35394),(2,t35395),(5,t35396),(6,t35397),(8,t35398)])
theorem t15909_ok : checkTreeNode 11 72 7 [2,0,0,1,5,0,0,4,0,3] [] [] t15909 = true := by
  dsimp only [t15909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35393_ok,t35394_ok,t35395_ok,t35396_ok,t35397_ok,t35398_ok]
  decide +kernel
def t15908 : CertTree := (.advance 0 2 t35392)
theorem t15908_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,0,4,6,3] [] [] t15908 = true := by
  dsimp only [t15908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35392_ok]
  decide +kernel
def t15907 : CertTree := (.advance 0 2 t35391)
theorem t15907_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,6,4,0,3] [] [] t15907 = true := by
  dsimp only [t15907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35391_ok]
  decide +kernel
def t15906 : CertTree := (.advance 0 2 t35390)
theorem t15906_ok : checkTreeNode 11 72 7 [2,5,0,1,0,6,0,4,0,3] [] [] t15906 = true := by
  dsimp only [t15906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35390_ok]
  decide +kernel
def t15905 : CertTree := (.conflictDup 0 2 3 5)
theorem t15905_ok : checkTreeNode 11 72 7 [2,5,0,1,6,0,0,4,0,3] [] [] t15905 = true := by
  decide +kernel
def t15904 : CertTree := (.conflictDup 0 2 2 4)
theorem t15904_ok : checkTreeNode 11 72 7 [2,5,6,1,0,0,0,4,0,3] [] [] t15904 = true := by
  decide +kernel
def t15903 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t15903_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,0,4,0,3] [6] [] t15903 = true := by
  decide +kernel
def t5476 : CertTree := (.branch false t15922 [(1,t15923),(2,t15924),(4,t15925),(5,t15926),(6,t15927)])
theorem t5476_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,4,5,3] [] [] t5476 = true := by
  dsimp only [t5476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15922_ok,t15923_ok,t15924_ok,t15925_ok,t15926_ok,t15927_ok]
  decide +kernel
def t5475 : CertTree := (.branch false t15916 [(1,t15917),(2,t15918),(4,t15919),(5,t15920),(8,t15921)])
theorem t5475_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,5,4,0,3] [] [] t5475 = true := by
  dsimp only [t5475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15916_ok,t15917_ok,t15918_ok,t15919_ok,t15920_ok,t15921_ok]
  decide +kernel
def t5474 : CertTree := (.branch false t15910 [(1,t15911),(2,t15912),(4,t15913),(6,t15914),(8,t15915)])
theorem t5474_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,0,4,0,3] [] [] t5474 = true := by
  dsimp only [t5474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15910_ok,t15911_ok,t15912_ok,t15913_ok,t15914_ok,t15915_ok]
  decide +kernel
def t5473 : CertTree := (.advance 3 5 t15909)
theorem t5473_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,0,4,0,3] [] [] t5473 = true := by
  dsimp only [t5473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15909_ok]
  decide +kernel
def t5472 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t5472_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,0,4,0,3] [] [] t5472 = true := by
  decide +kernel
def t5471 : CertTree := (.branch false t15903 [(2,t15904),(4,t15905),(5,t15906),(6,t15907),(8,t15908)])
theorem t5471_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,0,4,0,3] [] [] t5471 = true := by
  dsimp only [t5471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15903_ok,t15904_ok,t15905_ok,t15906_ok,t15907_ok,t15908_ok]
  decide +kernel
def t5470 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t5470_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,4,0,3] [5] [] t5470 = true := by
  decide +kernel
def t1460 : CertTree := (.conflictDup 0 2 3 5)
theorem t1460_ok : checkTreeNode 11 72 5 [3,2,0,1,4,0,0,0,0,0] [] [] t1460 = true := by
  decide +kernel
def t1459 : CertTree := (.conflictDup 0 2 2 4)
theorem t1459_ok : checkTreeNode 11 72 5 [3,2,4,1,0,0,0,0,0,0] [] [] t1459 = true := by
  decide +kernel
def t1458 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394834518828c2),(2,p 0xaaaaaa89e31482c418820c2),(2,p 0xaaaa9e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t1458_ok : checkTreeNode 11 72 5 [3,2,0,1,0,0,0,0,0,0] [4] [] t1458 = true := by
  decide +kernel
def t1456 : CertTree := (.branch false t5470 [(1,t5471),(2,t5472),(4,t5473),(5,t5474),(6,t5475),(8,t5476)])
theorem t1456_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,0,4,0,3] [] [] t1456 = true := by
  dsimp only [t1456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5470_ok,t5471_ok,t5472_ok,t5473_ok,t5474_ok,t5475_ok,t5476_ok]
  decide +kernel
end Pure11L72
