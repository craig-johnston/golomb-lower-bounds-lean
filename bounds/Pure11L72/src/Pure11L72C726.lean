import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230000 : CertTree := (.conflictDup 1 5 5 10)
theorem t230000_ok : checkTreeNode 11 72 18 [1,7,12,10,6,17,4,9,2,3] [] [] t230000 = true := by
  decide +kernel
def t229999 : CertTree := (.dual 1 [] [])
theorem t229999_ok : checkTreeNode 11 72 18 [1,7,12,10,6,0,4,9,2,3] [17] [] t229999 = true := by
  decide +kernel
def t228979 : CertTree := (.branch false t229999 [(5,t230000)])
theorem t228979_ok : checkTreeNode 11 72 17 [1,7,12,10,6,0,4,9,2,3] [] [] t228979 = true := by
  dsimp only [t228979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229999_ok,t230000_ok]
  decide +kernel
def t226745 : CertTree := (.conflictDup 1 3 7 10)
theorem t226745_ok : checkTreeNode 11 72 16 [1,8,12,11,7,6,4,15,2,3] [14] [] t226745 = true := by
  decide +kernel
def t226744 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226744_ok : checkTreeNode 11 72 16 [1,8,12,11,7,6,4,0,2,3] [15,14] [] t226744 = true := by
  decide +kernel
def t226743 : CertTree := (.conflictDup 1 3 7 10)
theorem t226743_ok : checkTreeNode 11 72 16 [1,8,12,10,6,7,4,15,2,3] [14] [] t226743 = true := by
  decide +kernel
def t226742 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226742_ok : checkTreeNode 11 72 16 [1,8,12,10,6,7,4,0,2,3] [15,14] [] t226742 = true := by
  decide +kernel
def t226741 : CertTree := (.conflictDup 3 5 7 10)
theorem t226741_ok : checkTreeNode 11 72 16 [1,8,10,14,6,7,4,15,2,3] [12] [] t226741 = true := by
  decide +kernel
def t226740 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226740_ok : checkTreeNode 11 72 16 [1,8,10,14,6,7,4,0,2,3] [15,12] [] t226740 = true := by
  decide +kernel
def t226739 : CertTree := (.conflictDup 0 3 7 10)
theorem t226739_ok : checkTreeNode 11 72 16 [1,10,9,7,6,8,4,15,2,3] [] [] t226739 = true := by
  decide +kernel
def t226738 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t226738_ok : checkTreeNode 11 72 16 [1,10,9,7,6,8,4,0,2,3] [15] [] t226738 = true := by
  decide +kernel
def t226737 : CertTree := (.conflictDup 2 4 7 10)
theorem t226737_ok : checkTreeNode 11 72 16 [1,9,7,13,6,8,4,15,2,3] [11] [] t226737 = true := by
  decide +kernel
def t226736 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226736_ok : checkTreeNode 11 72 16 [1,9,7,13,6,8,4,0,2,3] [15,11] [] t226736 = true := by
  decide +kernel
def t226735 : CertTree := (.advance 3 5 t228979)
theorem t226735_ok : checkTreeNode 11 72 16 [1,7,12,10,6,0,4,9,2,3] [] [] t226735 = true := by
  dsimp only [t226735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228979_ok]
  decide +kernel
def t222361 : CertTree := (.conflictDup 2 4 6 10)
theorem t222361_ok : checkTreeNode 11 72 15 [1,8,12,11,7,6,4,14,2,3] [] [] t222361 = true := by
  decide +kernel
def t222360 : CertTree := (.branch false t226744 [(7,t226745)])
theorem t222360_ok : checkTreeNode 11 72 15 [1,8,12,11,7,6,4,0,2,3] [14] [] t222360 = true := by
  dsimp only [t222360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226744_ok,t226745_ok]
  decide +kernel
def t222359 : CertTree := (.conflictDup 2 4 7 10)
theorem t222359_ok : checkTreeNode 11 72 15 [1,8,7,12,11,6,4,14,2,3] [13] [] t222359 = true := by
  decide +kernel
def t222358 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222358_ok : checkTreeNode 11 72 15 [1,8,7,12,11,6,4,0,2,3] [14,13] [] t222358 = true := by
  decide +kernel
def t222357 : CertTree := (.conflictDup 0 3 7 9)
theorem t222357_ok : checkTreeNode 11 72 15 [1,8,7,13,11,6,4,14,2,3] [12] [] t222357 = true := by
  decide +kernel
def t222356 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222356_ok : checkTreeNode 11 72 15 [1,8,7,13,11,6,4,0,2,3] [14,12] [] t222356 = true := by
  decide +kernel
def t222355 : CertTree := (.conflictDup 1 3 7 9)
theorem t222355_ok : checkTreeNode 11 72 15 [1,7,9,11,12,6,4,14,2,3] [13] [] t222355 = true := by
  decide +kernel
def t222354 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222354_ok : checkTreeNode 11 72 15 [1,7,9,11,12,6,4,0,2,3] [14,13] [] t222354 = true := by
  decide +kernel
def t222353 : CertTree := (.conflictDup 3 5 7 9)
theorem t222353_ok : checkTreeNode 11 72 15 [1,8,12,10,6,7,4,14,2,3] [] [] t222353 = true := by
  decide +kernel
def t222352 : CertTree := (.branch false t226742 [(7,t226743)])
theorem t222352_ok : checkTreeNode 11 72 15 [1,8,12,10,6,7,4,0,2,3] [14] [] t222352 = true := by
  dsimp only [t222352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226742_ok,t226743_ok]
  decide +kernel
def t222351 : CertTree := (.conflictDup 3 5 7 9)
theorem t222351_ok : checkTreeNode 11 72 15 [1,8,0,10,6,7,4,14,2,3] [12] [] t222351 = true := by
  decide +kernel
def t222350 : CertTree := (.conflictDup 0 3 3 6)
theorem t222350_ok : checkTreeNode 11 72 15 [1,8,14,10,6,7,4,0,2,3] [12] [] t222350 = true := by
  decide +kernel
def t222349 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222349_ok : checkTreeNode 11 72 15 [1,8,0,10,6,7,4,0,2,3] [14,12] [] t222349 = true := by
  decide +kernel
def t222348 : CertTree := (.conflictDup 0 3 7 10)
theorem t222348_ok : checkTreeNode 11 72 15 [1,8,10,0,6,7,4,14,2,3] [12] [] t222348 = true := by
  decide +kernel
def t222347 : CertTree := (.branch false t226740 [(7,t226741)])
theorem t222347_ok : checkTreeNode 11 72 15 [1,8,10,14,6,7,4,0,2,3] [12] [] t222347 = true := by
  dsimp only [t222347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226740_ok,t226741_ok]
  decide +kernel
def t222346 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222346_ok : checkTreeNode 11 72 15 [1,8,10,0,6,7,4,0,2,3] [14,12] [] t222346 = true := by
  decide +kernel
def t222345 : CertTree := (.branch false t226738 [(7,t226739)])
theorem t222345_ok : checkTreeNode 11 72 15 [1,10,9,7,6,8,4,0,2,3] [] [] t222345 = true := by
  dsimp only [t222345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226738_ok,t226739_ok]
  decide +kernel
def t222344 : CertTree := (.branch false t226736 [(7,t226737)])
theorem t222344_ok : checkTreeNode 11 72 15 [1,9,7,13,6,8,4,0,2,3] [11] [] t222344 = true := by
  dsimp only [t222344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226736_ok,t226737_ok]
  decide +kernel
def t222343 : CertTree := (.advance 6 9 t226735)
theorem t222343_ok : checkTreeNode 11 72 15 [1,7,12,10,6,0,4,9,2,3] [] [] t222343 = true := by
  dsimp only [t222343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226735_ok]
  decide +kernel
def t212188 : CertTree := (.branch false t222360 [(7,t222361)])
theorem t212188_ok : checkTreeNode 11 72 14 [1,8,12,11,7,6,4,0,2,3] [] [] t212188 = true := by
  dsimp only [t212188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222360_ok,t222361_ok]
  decide +kernel
def t212187 : CertTree := (.conflictDup 1 3 7 9)
theorem t212187_ok : checkTreeNode 11 72 14 [1,8,7,12,11,6,4,13,2,3] [] [] t212187 = true := by
  decide +kernel
def t212186 : CertTree := (.branch false t222358 [(7,t222359)])
theorem t212186_ok : checkTreeNode 11 72 14 [1,8,7,12,11,6,4,0,2,3] [13] [] t212186 = true := by
  dsimp only [t212186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222358_ok,t222359_ok]
  decide +kernel
def t212185 : CertTree := (.conflictDup 1 3 7 9)
theorem t212185_ok : checkTreeNode 11 72 14 [1,8,7,0,11,6,4,13,2,3] [12] [] t212185 = true := by
  decide +kernel
def t212184 : CertTree := (.branch false t222356 [(7,t222357)])
theorem t212184_ok : checkTreeNode 11 72 14 [1,8,7,13,11,6,4,0,2,3] [12] [] t212184 = true := by
  dsimp only [t212184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222356_ok,t222357_ok]
  decide +kernel
def t212183 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t212183_ok : checkTreeNode 11 72 14 [1,8,7,0,11,6,4,0,2,3] [13,12] [] t212183 = true := by
  decide +kernel
def t212182 : CertTree := (.conflictDup 0 3 6 10)
theorem t212182_ok : checkTreeNode 11 72 14 [1,7,13,11,9,6,4,12,2,3] [] [] t212182 = true := by
  decide +kernel
def t212181 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212181_ok : checkTreeNode 11 72 14 [1,7,0,11,9,6,4,12,2,3] [13] [] t212181 = true := by
  decide +kernel
def t212180 : CertTree := (.conflictDup 4 6 7 10)
theorem t212180_ok : checkTreeNode 11 72 14 [1,7,9,11,12,6,4,13,2,3] [] [] t212180 = true := by
  decide +kernel
def t212179 : CertTree := (.branch false t222354 [(7,t222355)])
theorem t212179_ok : checkTreeNode 11 72 14 [1,7,9,11,12,6,4,0,2,3] [13] [] t212179 = true := by
  dsimp only [t212179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222354_ok,t222355_ok]
  decide +kernel
def t212178 : CertTree := (.branch false t222352 [(7,t222353)])
theorem t212178_ok : checkTreeNode 11 72 14 [1,8,12,10,6,7,4,0,2,3] [] [] t212178 = true := by
  dsimp only [t212178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222352_ok,t222353_ok]
  decide +kernel
def t212177 : CertTree := (.branch false t222349 [(2,t222350),(7,t222351)])
theorem t212177_ok : checkTreeNode 11 72 14 [1,8,0,10,6,7,4,0,2,3] [12] [] t212177 = true := by
  dsimp only [t212177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222349_ok,t222350_ok,t222351_ok]
  decide +kernel
def t212176 : CertTree := (.branch false t222346 [(3,t222347),(7,t222348)])
theorem t212176_ok : checkTreeNode 11 72 14 [1,8,10,0,6,7,4,0,2,3] [12] [] t212176 = true := by
  dsimp only [t212176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222346_ok,t222347_ok,t222348_ok]
  decide +kernel
def t212175 : CertTree := (.advance 4 6 t222345)
theorem t212175_ok : checkTreeNode 11 72 14 [1,10,9,7,6,8,4,0,2,3] [] [] t212175 = true := by
  dsimp only [t212175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222345_ok]
  decide +kernel
def t212174 : CertTree := (.conflictDup 4 7 7 10)
theorem t212174_ok : checkTreeNode 11 72 14 [1,9,7,0,6,8,4,13,2,3] [11] [] t212174 = true := by
  decide +kernel
def t212173 : CertTree := (.advance 4 6 t222344)
theorem t212173_ok : checkTreeNode 11 72 14 [1,9,7,13,6,8,4,0,2,3] [11] [] t212173 = true := by
  dsimp only [t212173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222344_ok]
  decide +kernel
def t212172 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t212172_ok : checkTreeNode 11 72 14 [1,9,7,0,6,8,4,0,2,3] [13,11] [] t212172 = true := by
  decide +kernel
def t212171 : CertTree := (.advance 7 10 t222343)
theorem t212171_ok : checkTreeNode 11 72 14 [1,7,12,10,6,0,4,9,2,3] [] [] t212171 = true := by
  dsimp only [t212171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222343_ok]
  decide +kernel
def t192086 : CertTree := (.conflictDup 4 7 7 10)
theorem t192086_ok : checkTreeNode 11 72 13 [1,8,0,11,7,6,4,12,2,3] [] [] t192086 = true := by
  decide +kernel
def t192085 : CertTree := (.advance 4 6 t212188)
theorem t192085_ok : checkTreeNode 11 72 13 [1,8,12,11,7,6,4,0,2,3] [] [] t192085 = true := by
  dsimp only [t192085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212188_ok]
  decide +kernel
def t192084 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c318818c2),(3,p 0x18c6)] [])
theorem t192084_ok : checkTreeNode 11 72 13 [1,8,0,11,7,6,4,0,2,3] [12] [] t192084 = true := by
  decide +kernel
def t192083 : CertTree := (.conflictDup 4 7 7 10)
theorem t192083_ok : checkTreeNode 11 72 13 [1,8,11,0,7,6,4,12,2,3] [] [] t192083 = true := by
  decide +kernel
def t192082 : CertTree := (.conflictDup 1 3 3 5)
theorem t192082_ok : checkTreeNode 11 72 13 [1,8,11,12,7,6,4,0,2,3] [] [] t192082 = true := by
  decide +kernel
def t192081 : CertTree := (.dual 8 [(1,p 0x2a520e25061a2106),(4,p 0x2108)] [])
theorem t192081_ok : checkTreeNode 11 72 13 [1,8,11,0,7,6,4,0,2,3] [12] [] t192081 = true := by
  decide +kernel
def t192080 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t192080_ok : checkTreeNode 11 72 13 [1,8,0,7,12,6,4,11,2,3] [] [] t192080 = true := by
  decide +kernel
def t192079 : CertTree := (.conflictDup 1 3 6 10)
theorem t192079_ok : checkTreeNode 11 72 13 [1,8,12,7,0,6,4,11,2,3] [] [] t192079 = true := by
  decide +kernel
def t192078 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192078_ok : checkTreeNode 11 72 13 [1,8,0,7,0,6,4,11,2,3] [12] [] t192078 = true := by
  decide +kernel
def t192077 : CertTree := (.conflictDup 4 6 7 10)
theorem t192077_ok : checkTreeNode 11 72 13 [1,8,0,7,11,6,4,12,2,3] [] [] t192077 = true := by
  decide +kernel
def t192076 : CertTree := (.conflictDup 0 3 4 7)
theorem t192076_ok : checkTreeNode 11 72 13 [1,8,12,7,11,6,4,0,2,3] [] [] t192076 = true := by
  decide +kernel
def t192075 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t192075_ok : checkTreeNode 11 72 13 [1,8,0,7,11,6,4,0,2,3] [12] [] t192075 = true := by
  decide +kernel
def t192074 : CertTree := (.conflictDup 2 4 6 9)
theorem t192074_ok : checkTreeNode 11 72 13 [1,8,11,7,0,6,4,12,2,3] [] [] t192074 = true := by
  decide +kernel
def t192073 : CertTree := (.conflictDup 2 4 4 6)
theorem t192073_ok : checkTreeNode 11 72 13 [1,8,11,7,12,6,4,0,2,3] [] [] t192073 = true := by
  decide +kernel
def t192072 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c62902946)] [])
theorem t192072_ok : checkTreeNode 11 72 13 [1,8,11,7,0,6,4,0,2,3] [12] [] t192072 = true := by
  decide +kernel
def t192071 : CertTree := (.conflictDup 4 6 7 10)
theorem t192071_ok : checkTreeNode 11 72 13 [1,8,7,0,11,6,4,12,2,3] [] [] t192071 = true := by
  decide +kernel
def t192070 : CertTree := (.branch false t212186 [(7,t212187)])
theorem t192070_ok : checkTreeNode 11 72 13 [1,8,7,12,11,6,4,0,2,3] [] [] t192070 = true := by
  dsimp only [t192070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212186_ok,t212187_ok]
  decide +kernel
def t192069 : CertTree := (.branch false t212183 [(3,t212184),(7,t212185)])
theorem t192069_ok : checkTreeNode 11 72 13 [1,8,7,0,11,6,4,0,2,3] [12] [] t192069 = true := by
  dsimp only [t192069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212183_ok,t212184_ok,t212185_ok]
  decide +kernel
def t192068 : CertTree := (.conflictDup 2 4 6 9)
theorem t192068_ok : checkTreeNode 11 72 13 [1,8,7,11,0,6,4,12,2,3] [] [] t192068 = true := by
  decide +kernel
def t192067 : CertTree := (.conflictDup 2 4 4 6)
theorem t192067_ok : checkTreeNode 11 72 13 [1,8,7,11,12,6,4,0,2,3] [] [] t192067 = true := by
  decide +kernel
def t192066 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c62902946)] [])
theorem t192066_ok : checkTreeNode 11 72 13 [1,8,7,11,0,6,4,0,2,3] [12] [] t192066 = true := by
  decide +kernel
def t192065 : CertTree := (.branch false t212181 [(2,t212182)])
theorem t192065_ok : checkTreeNode 11 72 13 [1,7,0,11,9,6,4,12,2,3] [] [] t192065 = true := by
  dsimp only [t192065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212181_ok,t212182_ok]
  decide +kernel
def t192064 : CertTree := (.conflictDup 1 3 4 7)
theorem t192064_ok : checkTreeNode 11 72 13 [1,7,12,11,9,6,4,0,2,3] [] [] t192064 = true := by
  decide +kernel
def t192063 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t192063_ok : checkTreeNode 11 72 13 [1,7,0,11,9,6,4,0,2,3] [12] [] t192063 = true := by
  decide +kernel
def t192062 : CertTree := (.conflictDup 3 5 5 8)
theorem t192062_ok : checkTreeNode 11 72 13 [1,7,0,9,12,6,4,11,2,3] [] [] t192062 = true := by
  decide +kernel
def t192061 : CertTree := (.conflictDup 0 3 6 10)
theorem t192061_ok : checkTreeNode 11 72 13 [1,7,12,9,0,6,4,11,2,3] [] [] t192061 = true := by
  decide +kernel
def t192060 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192060_ok : checkTreeNode 11 72 13 [1,7,0,9,0,6,4,11,2,3] [12] [] t192060 = true := by
  decide +kernel
def t192059 : CertTree := (.conflictDup 4 6 7 10)
theorem t192059_ok : checkTreeNode 11 72 13 [1,7,0,9,11,6,4,12,2,3] [] [] t192059 = true := by
  decide +kernel
def t192058 : CertTree := (.conflictDup 2 4 4 7)
theorem t192058_ok : checkTreeNode 11 72 13 [1,7,12,9,11,6,4,0,2,3] [] [] t192058 = true := by
  decide +kernel
def t192057 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t192057_ok : checkTreeNode 11 72 13 [1,7,0,9,11,6,4,0,2,3] [12] [] t192057 = true := by
  decide +kernel
def t192056 : CertTree := (.conflictDup 1 3 6 9)
theorem t192056_ok : checkTreeNode 11 72 13 [1,7,11,9,0,6,4,12,2,3] [] [] t192056 = true := by
  decide +kernel
def t192055 : CertTree := (.conflictDup 1 3 4 6)
theorem t192055_ok : checkTreeNode 11 72 13 [1,7,11,9,12,6,4,0,2,3] [] [] t192055 = true := by
  decide +kernel
def t192054 : CertTree := (.dual 9 [(1,p 0x2a520e29061e3148)] [])
theorem t192054_ok : checkTreeNode 11 72 13 [1,7,11,9,0,6,4,0,2,3] [12] [] t192054 = true := by
  decide +kernel
def t192053 : CertTree := (.conflictDup 0 3 7 10)
theorem t192053_ok : checkTreeNode 11 72 13 [1,7,9,11,0,6,4,12,2,3] [] [] t192053 = true := by
  decide +kernel
def t192052 : CertTree := (.branch false t212179 [(7,t212180)])
theorem t192052_ok : checkTreeNode 11 72 13 [1,7,9,11,12,6,4,0,2,3] [] [] t192052 = true := by
  dsimp only [t192052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212179_ok,t212180_ok]
  decide +kernel
def t192051 : CertTree := (.dual 9 [(1,p 0x2a520e29061e3148)] [])
theorem t192051_ok : checkTreeNode 11 72 13 [1,7,9,11,0,6,4,0,2,3] [12] [] t192051 = true := by
  decide +kernel
def t192050 : CertTree := (.conflictDup 4 7 7 10)
theorem t192050_ok : checkTreeNode 11 72 13 [1,9,0,8,6,7,4,12,2,3] [] [] t192050 = true := by
  decide +kernel
def t192049 : CertTree := (.conflictDup 1 3 3 6)
theorem t192049_ok : checkTreeNode 11 72 13 [1,9,12,8,6,7,4,0,2,3] [] [] t192049 = true := by
  decide +kernel
def t192048 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c318818c2),(3,p 0x18c6)] [])
theorem t192048_ok : checkTreeNode 11 72 13 [1,9,0,8,6,7,4,0,2,3] [12] [] t192048 = true := by
  decide +kernel
def t192047 : CertTree := (.conflictDup 4 7 7 10)
theorem t192047_ok : checkTreeNode 11 72 13 [1,8,0,10,6,7,4,12,2,3] [] [] t192047 = true := by
  decide +kernel
def t192046 : CertTree := (.advance 4 6 t212178)
theorem t192046_ok : checkTreeNode 11 72 13 [1,8,12,10,6,7,4,0,2,3] [] [] t192046 = true := by
  dsimp only [t192046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212178_ok]
  decide +kernel
def t192045 : CertTree := (.advance 4 6 t212177)
theorem t192045_ok : checkTreeNode 11 72 13 [1,8,0,10,6,7,4,0,2,3] [12] [] t192045 = true := by
  dsimp only [t192045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212177_ok]
  decide +kernel
def t192044 : CertTree := (.conflictDup 4 7 7 10)
theorem t192044_ok : checkTreeNode 11 72 13 [1,8,10,0,6,7,4,12,2,3] [] [] t192044 = true := by
  decide +kernel
def t192043 : CertTree := (.conflictDup 1 3 3 5)
theorem t192043_ok : checkTreeNode 11 72 13 [1,8,10,12,6,7,4,0,2,3] [] [] t192043 = true := by
  decide +kernel
def t192042 : CertTree := (.advance 4 6 t212176)
theorem t192042_ok : checkTreeNode 11 72 13 [1,8,10,0,6,7,4,0,2,3] [12] [] t192042 = true := by
  dsimp only [t192042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212176_ok]
  decide +kernel
def t192041 : CertTree := (.advance 3 5 t212175)
theorem t192041_ok : checkTreeNode 11 72 13 [1,10,9,7,6,8,4,0,2,3] [] [] t192041 = true := by
  dsimp only [t192041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212175_ok]
  decide +kernel
def t192040 : CertTree := (.conflictDup 5 7 7 9)
theorem t192040_ok : checkTreeNode 11 72 13 [1,8,0,7,6,10,4,12,2,3] [11] [] t192040 = true := by
  decide +kernel
def t192039 : CertTree := (.conflictDup 1 3 4 7)
theorem t192039_ok : checkTreeNode 11 72 13 [1,8,12,7,6,10,4,0,2,3] [11] [] t192039 = true := by
  decide +kernel
def t192038 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192038_ok : checkTreeNode 11 72 13 [1,8,0,7,6,10,4,0,2,3] [12,11] [] t192038 = true := by
  decide +kernel
def t192037 : CertTree := (.conflictDup 4 6 7 10)
theorem t192037_ok : checkTreeNode 11 72 13 [1,8,0,7,6,11,4,12,2,3] [10] [] t192037 = true := by
  decide +kernel
def t192036 : CertTree := (.conflictDup 0 3 4 7)
theorem t192036_ok : checkTreeNode 11 72 13 [1,8,12,7,6,11,4,0,2,3] [10] [] t192036 = true := by
  decide +kernel
def t192035 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192035_ok : checkTreeNode 11 72 13 [1,8,0,7,6,11,4,0,2,3] [12,10] [] t192035 = true := by
  decide +kernel
def t192034 : CertTree := (.branch false t212172 [(3,t212173),(7,t212174)])
theorem t192034_ok : checkTreeNode 11 72 13 [1,9,7,0,6,8,4,0,2,3] [11] [] t192034 = true := by
  dsimp only [t192034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212172_ok,t212173_ok,t212174_ok]
  decide +kernel
def t192033 : CertTree := (.conflictDup 4 6 6 10)
theorem t192033_ok : checkTreeNode 11 72 13 [1,7,0,10,6,12,4,9,2,3] [] [] t192033 = true := by
  decide +kernel
def t192032 : CertTree := (.advance 6 8 t212171)
theorem t192032_ok : checkTreeNode 11 72 13 [1,7,12,10,6,0,4,9,2,3] [] [] t192032 = true := by
  dsimp only [t192032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212171_ok]
  decide +kernel
def t192031 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192031_ok : checkTreeNode 11 72 13 [1,7,0,10,6,0,4,9,2,3] [12] [] t192031 = true := by
  decide +kernel
def t192030 : CertTree := (.conflictDup 3 5 6 8)
theorem t192030_ok : checkTreeNode 11 72 13 [1,7,0,10,6,9,4,12,2,3] [11] [] t192030 = true := by
  decide +kernel
def t192029 : CertTree := (.conflictDup 1 3 4 7)
theorem t192029_ok : checkTreeNode 11 72 13 [1,7,12,10,6,9,4,0,2,3] [11] [] t192029 = true := by
  decide +kernel
def t192028 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192028_ok : checkTreeNode 11 72 13 [1,7,0,10,6,9,4,0,2,3] [12,11] [] t192028 = true := by
  decide +kernel
def t192027 : CertTree := (.conflictDup 1 3 7 10)
theorem t192027_ok : checkTreeNode 11 72 13 [1,7,10,0,6,9,4,12,2,3] [11] [] t192027 = true := by
  decide +kernel
def t192026 : CertTree := (.conflictDup 0 3 3 5)
theorem t192026_ok : checkTreeNode 11 72 13 [1,7,10,12,6,9,4,0,2,3] [11] [] t192026 = true := by
  decide +kernel
def t192025 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t192025_ok : checkTreeNode 11 72 13 [1,7,10,0,6,9,4,0,2,3] [12,11] [] t192025 = true := by
  decide +kernel
def t192024 : CertTree := (.conflictDup 3 5 7 10)
theorem t192024_ok : checkTreeNode 11 72 13 [1,7,0,11,6,9,4,12,2,3] [10] [] t192024 = true := by
  decide +kernel
def t192023 : CertTree := (.conflictDup 1 3 4 7)
theorem t192023_ok : checkTreeNode 11 72 13 [1,7,12,11,6,9,4,0,2,3] [10] [] t192023 = true := by
  decide +kernel
def t192022 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192022_ok : checkTreeNode 11 72 13 [1,7,0,11,6,9,4,0,2,3] [12,10] [] t192022 = true := by
  decide +kernel
def t192021 : CertTree := (.conflictDup 5 7 7 9)
theorem t192021_ok : checkTreeNode 11 72 13 [1,7,0,9,6,10,4,12,2,3] [11] [] t192021 = true := by
  decide +kernel
def t192020 : CertTree := (.conflictDup 0 3 4 7)
theorem t192020_ok : checkTreeNode 11 72 13 [1,7,12,9,6,10,4,0,2,3] [11] [] t192020 = true := by
  decide +kernel
def t192019 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192019_ok : checkTreeNode 11 72 13 [1,7,0,9,6,10,4,0,2,3] [12,11] [] t192019 = true := by
  decide +kernel
def t192018 : CertTree := (.conflictDup 1 3 7 10)
theorem t192018_ok : checkTreeNode 11 72 13 [1,7,10,9,6,0,4,12,2,3] [11] [] t192018 = true := by
  decide +kernel
def t192017 : CertTree := (.conflictDup 0 3 4 6)
theorem t192017_ok : checkTreeNode 11 72 13 [1,7,10,9,6,12,4,0,2,3] [11] [] t192017 = true := by
  decide +kernel
def t192016 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192016_ok : checkTreeNode 11 72 13 [1,7,10,9,6,0,4,0,2,3] [12,11] [] t192016 = true := by
  decide +kernel
def t192015 : CertTree := (.conflictDup 1 3 6 9)
theorem t192015_ok : checkTreeNode 11 72 13 [1,7,11,9,6,0,4,12,2,3] [10] [] t192015 = true := by
  decide +kernel
def t192014 : CertTree := (.conflictDup 1 3 4 6)
theorem t192014_ok : checkTreeNode 11 72 13 [1,7,11,9,6,12,4,0,2,3] [10] [] t192014 = true := by
  decide +kernel
def t192013 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192013_ok : checkTreeNode 11 72 13 [1,7,11,9,6,0,4,0,2,3] [12,10] [] t192013 = true := by
  decide +kernel
def t162778 : CertTree := (.conflictDup 4 6 7 9)
theorem t162778_ok : checkTreeNode 11 72 12 [1,8,0,0,7,6,4,11,2,3] [] [] t162778 = true := by
  decide +kernel
def t162777 : CertTree := (.branch false t192084 [(2,t192085),(7,t192086)])
theorem t162777_ok : checkTreeNode 11 72 12 [1,8,0,11,7,6,4,0,2,3] [] [] t162777 = true := by
  dsimp only [t162777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192084_ok,t192085_ok,t192086_ok]
  decide +kernel
def t162776 : CertTree := (.branch false t192081 [(3,t192082),(7,t192083)])
theorem t162776_ok : checkTreeNode 11 72 12 [1,8,11,0,7,6,4,0,2,3] [] [] t162776 = true := by
  dsimp only [t162776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192081_ok,t192082_ok,t192083_ok]
  decide +kernel
def t162775 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t162775_ok : checkTreeNode 11 72 12 [1,8,0,0,7,6,4,0,2,3] [11] [] t162775 = true := by
  decide +kernel
def t162774 : CertTree := (.conflictDup 2 4 7 10)
theorem t162774_ok : checkTreeNode 11 72 12 [1,0,9,7,8,6,4,11,2,3] [] [] t162774 = true := by
  decide +kernel
def t162773 : CertTree := (.conflictDup 0 3 3 6)
theorem t162773_ok : checkTreeNode 11 72 12 [1,11,9,7,8,6,4,0,2,3] [] [] t162773 = true := by
  decide +kernel
def t162772 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162772_ok : checkTreeNode 11 72 12 [1,0,9,7,8,6,4,0,2,3] [11] [] t162772 = true := by
  decide +kernel
def t162771 : CertTree := (.branch false t192078 [(2,t192079),(4,t192080)])
theorem t162771_ok : checkTreeNode 11 72 12 [1,8,0,7,0,6,4,11,2,3] [] [] t162771 = true := by
  dsimp only [t162771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192078_ok,t192079_ok,t192080_ok]
  decide +kernel
def t162770 : CertTree := (.branch false t192075 [(2,t192076),(7,t192077)])
theorem t162770_ok : checkTreeNode 11 72 12 [1,8,0,7,11,6,4,0,2,3] [] [] t162770 = true := by
  dsimp only [t162770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192075_ok,t192076_ok,t192077_ok]
  decide +kernel
def t162769 : CertTree := (.branch false t192072 [(4,t192073),(7,t192074)])
theorem t162769_ok : checkTreeNode 11 72 12 [1,8,11,7,0,6,4,0,2,3] [] [] t162769 = true := by
  dsimp only [t162769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192072_ok,t192073_ok,t192074_ok]
  decide +kernel
def t162768 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t162768_ok : checkTreeNode 11 72 12 [1,8,0,7,0,6,4,0,2,3] [11] [] t162768 = true := by
  decide +kernel
def t162767 : CertTree := (.conflictDup 2 4 7 10)
theorem t162767_ok : checkTreeNode 11 72 12 [1,0,7,9,8,6,4,11,2,3] [] [] t162767 = true := by
  decide +kernel
def t162766 : CertTree := (.conflictDup 1 3 4 7)
theorem t162766_ok : checkTreeNode 11 72 12 [1,11,7,9,8,6,4,0,2,3] [] [] t162766 = true := by
  decide +kernel
def t162765 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162765_ok : checkTreeNode 11 72 12 [1,0,7,9,8,6,4,0,2,3] [11] [] t162765 = true := by
  decide +kernel
def t162764 : CertTree := (.conflictDup 0 3 7 10)
theorem t162764_ok : checkTreeNode 11 72 12 [1,8,7,0,0,6,4,11,2,3] [] [] t162764 = true := by
  decide +kernel
def t162763 : CertTree := (.branch false t192069 [(3,t192070),(7,t192071)])
theorem t162763_ok : checkTreeNode 11 72 12 [1,8,7,0,11,6,4,0,2,3] [] [] t162763 = true := by
  dsimp only [t162763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192069_ok,t192070_ok,t192071_ok]
  decide +kernel
def t162762 : CertTree := (.branch false t192066 [(4,t192067),(7,t192068)])
theorem t162762_ok : checkTreeNode 11 72 12 [1,8,7,11,0,6,4,0,2,3] [] [] t162762 = true := by
  dsimp only [t162762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192066_ok,t192067_ok,t192068_ok]
  decide +kernel
def t162761 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t162761_ok : checkTreeNode 11 72 12 [1,8,7,0,0,6,4,0,2,3] [11] [] t162761 = true := by
  decide +kernel
def t162760 : CertTree := (.conflictDup 4 6 6 8)
theorem t162760_ok : checkTreeNode 11 72 12 [1,7,0,0,9,6,4,11,2,3] [] [] t162760 = true := by
  decide +kernel
def t162759 : CertTree := (.branch false t192063 [(2,t192064),(7,t192065)])
theorem t162759_ok : checkTreeNode 11 72 12 [1,7,0,11,9,6,4,0,2,3] [] [] t162759 = true := by
  dsimp only [t162759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192063_ok,t192064_ok,t192065_ok]
  decide +kernel
def t162758 : CertTree := (.conflictDup 0 3 4 7)
theorem t162758_ok : checkTreeNode 11 72 12 [1,7,11,0,9,6,4,0,2,3] [] [] t162758 = true := by
  decide +kernel
def t162757 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t162757_ok : checkTreeNode 11 72 12 [1,7,0,0,9,6,4,0,2,3] [11] [] t162757 = true := by
  decide +kernel
def t162756 : CertTree := (.branch false t192060 [(2,t192061),(4,t192062)])
theorem t162756_ok : checkTreeNode 11 72 12 [1,7,0,9,0,6,4,11,2,3] [] [] t162756 = true := by
  dsimp only [t162756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192060_ok,t192061_ok,t192062_ok]
  decide +kernel
def t162755 : CertTree := (.branch false t192057 [(2,t192058),(7,t192059)])
theorem t162755_ok : checkTreeNode 11 72 12 [1,7,0,9,11,6,4,0,2,3] [] [] t162755 = true := by
  dsimp only [t162755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192057_ok,t192058_ok,t192059_ok]
  decide +kernel
def t162754 : CertTree := (.branch false t192054 [(4,t192055),(7,t192056)])
theorem t162754_ok : checkTreeNode 11 72 12 [1,7,11,9,0,6,4,0,2,3] [] [] t162754 = true := by
  dsimp only [t162754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192054_ok,t192055_ok,t192056_ok]
  decide +kernel
def t162753 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t162753_ok : checkTreeNode 11 72 12 [1,7,0,9,0,6,4,0,2,3] [11] [] t162753 = true := by
  decide +kernel
def t162752 : CertTree := (.conflictDup 1 3 7 10)
theorem t162752_ok : checkTreeNode 11 72 12 [1,7,9,0,0,6,4,11,2,3] [] [] t162752 = true := by
  decide +kernel
def t162751 : CertTree := (.conflictDup 0 3 4 6)
theorem t162751_ok : checkTreeNode 11 72 12 [1,7,9,0,11,6,4,0,2,3] [] [] t162751 = true := by
  decide +kernel
def t162750 : CertTree := (.branch false t192051 [(4,t192052),(7,t192053)])
theorem t162750_ok : checkTreeNode 11 72 12 [1,7,9,11,0,6,4,0,2,3] [] [] t162750 = true := by
  dsimp only [t162750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192051_ok,t192052_ok,t192053_ok]
  decide +kernel
def t162749 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t162749_ok : checkTreeNode 11 72 12 [1,7,9,0,0,6,4,0,2,3] [11] [] t162749 = true := by
  decide +kernel
def t162748 : CertTree := (.branch false t192048 [(2,t192049),(7,t192050)])
theorem t162748_ok : checkTreeNode 11 72 12 [1,9,0,8,6,7,4,0,2,3] [] [] t162748 = true := by
  dsimp only [t162748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192048_ok,t192049_ok,t192050_ok]
  decide +kernel
def t162747 : CertTree := (.branch false t192045 [(2,t192046),(7,t192047)])
theorem t162747_ok : checkTreeNode 11 72 12 [1,8,0,10,6,7,4,0,2,3] [] [] t162747 = true := by
  dsimp only [t162747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192045_ok,t192046_ok,t192047_ok]
  decide +kernel
def t162746 : CertTree := (.branch false t192042 [(3,t192043),(7,t192044)])
theorem t162746_ok : checkTreeNode 11 72 12 [1,8,10,0,6,7,4,0,2,3] [] [] t162746 = true := by
  dsimp only [t162746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192042_ok,t192043_ok,t192044_ok]
  decide +kernel
def t162745 : CertTree := (.advance 5 7 t192041)
theorem t162745_ok : checkTreeNode 11 72 12 [1,10,9,7,6,8,4,0,2,3] [] [] t162745 = true := by
  dsimp only [t162745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192041_ok]
  decide +kernel
def t162744 : CertTree := (.conflictDup 3 5 7 9)
theorem t162744_ok : checkTreeNode 11 72 12 [1,9,0,7,6,8,4,11,2,3] [] [] t162744 = true := by
  decide +kernel
def t162743 : CertTree := (.conflictDup 2 4 4 7)
theorem t162743_ok : checkTreeNode 11 72 12 [1,9,11,7,6,8,4,0,2,3] [] [] t162743 = true := by
  decide +kernel
def t162742 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24318818c2),(4285,p 0x18c6)] [])
theorem t162742_ok : checkTreeNode 11 72 12 [1,9,0,7,6,8,4,0,2,3] [11] [] t162742 = true := by
  decide +kernel
def t162741 : CertTree := (.conflictDup 3 5 7 9)
theorem t162741_ok : checkTreeNode 11 72 12 [1,9,8,7,6,0,4,11,2,3] [] [] t162741 = true := by
  decide +kernel
def t162740 : CertTree := (.conflictDup 2 4 5 7)
theorem t162740_ok : checkTreeNode 11 72 12 [1,9,8,7,6,11,4,0,2,3] [] [] t162740 = true := by
  decide +kernel
def t162739 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162739_ok : checkTreeNode 11 72 12 [1,9,8,7,6,0,4,0,2,3] [11] [] t162739 = true := by
  decide +kernel
def t162738 : CertTree := (.conflictDup 5 7 7 10)
theorem t162738_ok : checkTreeNode 11 72 12 [1,8,0,7,6,11,4,10,2,3] [] [] t162738 = true := by
  decide +kernel
def t162737 : CertTree := (.conflictDup 1 3 6 10)
theorem t162737_ok : checkTreeNode 11 72 12 [1,8,11,7,6,0,4,10,2,3] [] [] t162737 = true := by
  decide +kernel
def t162736 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162736_ok : checkTreeNode 11 72 12 [1,8,0,7,6,0,4,10,2,3] [11] [] t162736 = true := by
  decide +kernel
def t162735 : CertTree := (.conflictDup 4 6 7 10)
theorem t162735_ok : checkTreeNode 11 72 12 [1,8,0,7,6,10,4,11,2,3] [] [] t162735 = true := by
  decide +kernel
def t162734 : CertTree := (.conflictDup 0 3 4 7)
theorem t162734_ok : checkTreeNode 11 72 12 [1,8,11,7,6,10,4,0,2,3] [] [] t162734 = true := by
  decide +kernel
def t162733 : CertTree := (.branch false t192038 [(2,t192039),(7,t192040)])
theorem t162733_ok : checkTreeNode 11 72 12 [1,8,0,7,6,10,4,0,2,3] [11] [] t162733 = true := by
  dsimp only [t162733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192038_ok,t192039_ok,t192040_ok]
  decide +kernel
def t162732 : CertTree := (.conflictDup 3 5 7 9)
theorem t162732_ok : checkTreeNode 11 72 12 [1,8,10,7,6,0,4,11,2,3] [] [] t162732 = true := by
  decide +kernel
def t162731 : CertTree := (.conflictDup 2 4 4 6)
theorem t162731_ok : checkTreeNode 11 72 12 [1,8,10,7,6,11,4,0,2,3] [] [] t162731 = true := by
  decide +kernel
def t162730 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162730_ok : checkTreeNode 11 72 12 [1,8,10,7,6,0,4,0,2,3] [11] [] t162730 = true := by
  decide +kernel
def t162729 : CertTree := (.conflictDup 3 5 7 9)
theorem t162729_ok : checkTreeNode 11 72 12 [1,8,0,7,6,0,4,11,2,3] [10] [] t162729 = true := by
  decide +kernel
def t162728 : CertTree := (.branch false t192035 [(2,t192036),(7,t192037)])
theorem t162728_ok : checkTreeNode 11 72 12 [1,8,0,7,6,11,4,0,2,3] [10] [] t162728 = true := by
  dsimp only [t162728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192035_ok,t192036_ok,t192037_ok]
  decide +kernel
def t162727 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162727_ok : checkTreeNode 11 72 12 [1,8,11,7,6,0,4,0,2,3] [10] [] t162727 = true := by
  decide +kernel
def t162726 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162726_ok : checkTreeNode 11 72 12 [1,8,0,7,6,0,4,0,2,3] [11,10] [] t162726 = true := by
  decide +kernel
def t162725 : CertTree := (.conflictDup 1 3 7 10)
theorem t162725_ok : checkTreeNode 11 72 12 [1,9,7,0,6,8,4,11,2,3] [] [] t162725 = true := by
  decide +kernel
def t162724 : CertTree := (.conflictDup 2 4 4 7)
theorem t162724_ok : checkTreeNode 11 72 12 [1,9,7,11,6,8,4,0,2,3] [] [] t162724 = true := by
  decide +kernel
def t162723 : CertTree := (.advance 5 7 t192034)
theorem t162723_ok : checkTreeNode 11 72 12 [1,9,7,0,6,8,4,0,2,3] [11] [] t162723 = true := by
  dsimp only [t162723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192034_ok]
  decide +kernel
def t162722 : CertTree := (.conflictDup 1 3 7 10)
theorem t162722_ok : checkTreeNode 11 72 12 [1,9,7,8,6,0,4,11,2,3] [] [] t162722 = true := by
  decide +kernel
def t162721 : CertTree := (.conflictDup 2 4 5 7)
theorem t162721_ok : checkTreeNode 11 72 12 [1,9,7,8,6,11,4,0,2,3] [] [] t162721 = true := by
  decide +kernel
def t162720 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162720_ok : checkTreeNode 11 72 12 [1,9,7,8,6,0,4,0,2,3] [11] [] t162720 = true := by
  decide +kernel
def t162719 : CertTree := (.conflictDup 0 3 7 10)
theorem t162719_ok : checkTreeNode 11 72 12 [1,8,7,0,6,0,4,11,2,3] [10] [] t162719 = true := by
  decide +kernel
def t162718 : CertTree := (.conflictDup 1 3 5 7)
theorem t162718_ok : checkTreeNode 11 72 12 [1,8,7,0,6,11,4,0,2,3] [10] [] t162718 = true := by
  decide +kernel
def t162717 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162717_ok : checkTreeNode 11 72 12 [1,8,7,11,6,0,4,0,2,3] [10] [] t162717 = true := by
  decide +kernel
def t162716 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t162716_ok : checkTreeNode 11 72 12 [1,8,7,0,6,0,4,0,2,3] [11,10] [] t162716 = true := by
  decide +kernel
def t162715 : CertTree := (.branch false t192031 [(2,t192032),(5,t192033)])
theorem t162715_ok : checkTreeNode 11 72 12 [1,7,0,10,6,0,4,9,2,3] [] [] t162715 = true := by
  dsimp only [t162715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192031_ok,t192032_ok,t192033_ok]
  decide +kernel
def t162714 : CertTree := (.conflictDup 3 5 7 10)
theorem t162714_ok : checkTreeNode 11 72 12 [1,7,0,10,6,9,4,11,2,3] [] [] t162714 = true := by
  decide +kernel
def t162713 : CertTree := (.conflictDup 0 3 4 7)
theorem t162713_ok : checkTreeNode 11 72 12 [1,7,11,10,6,9,4,0,2,3] [] [] t162713 = true := by
  decide +kernel
def t162712 : CertTree := (.branch false t192028 [(2,t192029),(7,t192030)])
theorem t162712_ok : checkTreeNode 11 72 12 [1,7,0,10,6,9,4,0,2,3] [11] [] t162712 = true := by
  dsimp only [t162712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192028_ok,t192029_ok,t192030_ok]
  decide +kernel
def t162711 : CertTree := (.conflictDup 5 7 7 9)
theorem t162711_ok : checkTreeNode 11 72 12 [1,7,10,0,6,9,4,11,2,3] [] [] t162711 = true := by
  decide +kernel
def t162710 : CertTree := (.conflictDup 1 3 3 5)
theorem t162710_ok : checkTreeNode 11 72 12 [1,7,10,11,6,9,4,0,2,3] [] [] t162710 = true := by
  decide +kernel
def t162709 : CertTree := (.branch false t192025 [(3,t192026),(7,t192027)])
theorem t162709_ok : checkTreeNode 11 72 12 [1,7,10,0,6,9,4,0,2,3] [11] [] t162709 = true := by
  dsimp only [t162709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192025_ok,t192026_ok,t192027_ok]
  decide +kernel
def t162708 : CertTree := (.conflictDup 5 7 7 9)
theorem t162708_ok : checkTreeNode 11 72 12 [1,7,0,0,6,9,4,11,2,3] [10] [] t162708 = true := by
  decide +kernel
def t162707 : CertTree := (.branch false t192022 [(2,t192023),(7,t192024)])
theorem t162707_ok : checkTreeNode 11 72 12 [1,7,0,11,6,9,4,0,2,3] [10] [] t162707 = true := by
  dsimp only [t162707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192022_ok,t192023_ok,t192024_ok]
  decide +kernel
def t162706 : CertTree := (.conflictDup 0 3 4 7)
theorem t162706_ok : checkTreeNode 11 72 12 [1,7,11,0,6,9,4,0,2,3] [10] [] t162706 = true := by
  decide +kernel
def t162705 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t162705_ok : checkTreeNode 11 72 12 [1,7,0,0,6,9,4,0,2,3] [11,10] [] t162705 = true := by
  decide +kernel
def t162704 : CertTree := (.conflictDup 4 6 7 10)
theorem t162704_ok : checkTreeNode 11 72 12 [1,7,0,9,6,10,4,11,2,3] [] [] t162704 = true := by
  decide +kernel
def t162703 : CertTree := (.conflictDup 2 4 4 7)
theorem t162703_ok : checkTreeNode 11 72 12 [1,7,11,9,6,10,4,0,2,3] [] [] t162703 = true := by
  decide +kernel
def t162702 : CertTree := (.branch false t192019 [(2,t192020),(7,t192021)])
theorem t162702_ok : checkTreeNode 11 72 12 [1,7,0,9,6,10,4,0,2,3] [11] [] t162702 = true := by
  dsimp only [t162702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192019_ok,t192020_ok,t192021_ok]
  decide +kernel
def t162701 : CertTree := (.conflictDup 1 3 6 9)
theorem t162701_ok : checkTreeNode 11 72 12 [1,7,10,9,6,0,4,11,2,3] [] [] t162701 = true := by
  decide +kernel
def t162700 : CertTree := (.conflictDup 3 5 5 7)
theorem t162700_ok : checkTreeNode 11 72 12 [1,7,10,9,6,11,4,0,2,3] [] [] t162700 = true := by
  decide +kernel
def t162699 : CertTree := (.branch false t192016 [(5,t192017),(7,t192018)])
theorem t162699_ok : checkTreeNode 11 72 12 [1,7,10,9,6,0,4,0,2,3] [11] [] t162699 = true := by
  dsimp only [t162699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192016_ok,t192017_ok,t192018_ok]
  decide +kernel
def t162698 : CertTree := (.conflictDup 3 5 6 8)
theorem t162698_ok : checkTreeNode 11 72 12 [1,7,0,9,6,0,4,11,2,3] [10] [] t162698 = true := by
  decide +kernel
def t162697 : CertTree := (.conflictDup 3 5 5 7)
theorem t162697_ok : checkTreeNode 11 72 12 [1,7,0,9,6,11,4,0,2,3] [10] [] t162697 = true := by
  decide +kernel
def t162696 : CertTree := (.branch false t192013 [(5,t192014),(7,t192015)])
theorem t162696_ok : checkTreeNode 11 72 12 [1,7,11,9,6,0,4,0,2,3] [10] [] t162696 = true := by
  dsimp only [t162696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192013_ok,t192014_ok,t192015_ok]
  decide +kernel
def t162695 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162695_ok : checkTreeNode 11 72 12 [1,7,0,9,6,0,4,0,2,3] [11,10] [] t162695 = true := by
  decide +kernel
def t162694 : CertTree := (.conflictDup 1 3 7 10)
theorem t162694_ok : checkTreeNode 11 72 12 [1,7,9,0,6,0,4,11,2,3] [10] [] t162694 = true := by
  decide +kernel
def t162693 : CertTree := (.conflictDup 0 3 4 6)
theorem t162693_ok : checkTreeNode 11 72 12 [1,7,9,0,6,11,4,0,2,3] [10] [] t162693 = true := by
  decide +kernel
def t162692 : CertTree := (.conflictDup 0 3 3 5)
theorem t162692_ok : checkTreeNode 11 72 12 [1,7,9,11,6,0,4,0,2,3] [10] [] t162692 = true := by
  decide +kernel
def t162691 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t162691_ok : checkTreeNode 11 72 12 [1,7,9,0,6,0,4,0,2,3] [11,10] [] t162691 = true := by
  decide +kernel
def t126294 : CertTree := (.branch false t162775 [(2,t162776),(3,t162777),(7,t162778)])
theorem t126294_ok : checkTreeNode 11 72 11 [1,8,0,0,7,6,4,0,2,3] [] [] t126294 = true := by
  dsimp only [t126294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162775_ok,t162776_ok,t162777_ok,t162778_ok]
  decide +kernel
def t126293 : CertTree := (.branch false t162772 [(1,t162773),(7,t162774)])
theorem t126293_ok : checkTreeNode 11 72 11 [1,0,9,7,8,6,4,0,2,3] [] [] t126293 = true := by
  dsimp only [t126293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162772_ok,t162773_ok,t162774_ok]
  decide +kernel
def t126292 : CertTree := (.branch false t162768 [(2,t162769),(4,t162770),(7,t162771)])
theorem t126292_ok : checkTreeNode 11 72 11 [1,8,0,7,0,6,4,0,2,3] [] [] t126292 = true := by
  dsimp only [t126292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162768_ok,t162769_ok,t162770_ok,t162771_ok]
  decide +kernel
def t126291 : CertTree := (.branch false t162765 [(1,t162766),(7,t162767)])
theorem t126291_ok : checkTreeNode 11 72 11 [1,0,7,9,8,6,4,0,2,3] [] [] t126291 = true := by
  dsimp only [t126291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162765_ok,t162766_ok,t162767_ok]
  decide +kernel
def t126290 : CertTree := (.branch false t162761 [(3,t162762),(4,t162763),(7,t162764)])
theorem t126290_ok : checkTreeNode 11 72 11 [1,8,7,0,0,6,4,0,2,3] [] [] t126290 = true := by
  dsimp only [t126290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162761_ok,t162762_ok,t162763_ok,t162764_ok]
  decide +kernel
def t126289 : CertTree := (.branch false t162757 [(2,t162758),(3,t162759),(7,t162760)])
theorem t126289_ok : checkTreeNode 11 72 11 [1,7,0,0,9,6,4,0,2,3] [] [] t126289 = true := by
  dsimp only [t126289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162757_ok,t162758_ok,t162759_ok,t162760_ok]
  decide +kernel
def t126288 : CertTree := (.branch false t162753 [(2,t162754),(4,t162755),(7,t162756)])
theorem t126288_ok : checkTreeNode 11 72 11 [1,7,0,9,0,6,4,0,2,3] [] [] t126288 = true := by
  dsimp only [t126288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162753_ok,t162754_ok,t162755_ok,t162756_ok]
  decide +kernel
def t126287 : CertTree := (.branch false t162749 [(3,t162750),(4,t162751),(7,t162752)])
theorem t126287_ok : checkTreeNode 11 72 11 [1,7,9,0,0,6,4,0,2,3] [] [] t126287 = true := by
  dsimp only [t126287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162749_ok,t162750_ok,t162751_ok,t162752_ok]
  decide +kernel
def t126286 : CertTree := (.advance 5 7 t162748)
theorem t126286_ok : checkTreeNode 11 72 11 [1,9,0,8,6,7,4,0,2,3] [] [] t126286 = true := by
  dsimp only [t126286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162748_ok]
  decide +kernel
def t126285 : CertTree := (.dual 2 [(2,p 0x1218c6)] [])
theorem t126285_ok : checkTreeNode 11 72 11 [1,8,0,0,6,7,4,10,2,3] [] [] t126285 = true := by
  decide +kernel
def t126284 : CertTree := (.advance 5 7 t162747)
theorem t126284_ok : checkTreeNode 11 72 11 [1,8,0,10,6,7,4,0,2,3] [] [] t126284 = true := by
  dsimp only [t126284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162747_ok]
  decide +kernel
def t126283 : CertTree := (.advance 5 7 t162746)
theorem t126283_ok : checkTreeNode 11 72 11 [1,8,10,0,6,7,4,0,2,3] [] [] t126283 = true := by
  dsimp only [t126283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162746_ok]
  decide +kernel
def t126282 : CertTree := (.dual 2 [(1,p 0x25081218c6),(1,p 0x1218c6)] [])
theorem t126282_ok : checkTreeNode 11 72 11 [1,8,0,0,6,7,4,0,2,3] [10] [] t126282 = true := by
  decide +kernel
def t126281 : CertTree := (.conflictDup 5 7 7 9)
theorem t126281_ok : checkTreeNode 11 72 11 [1,0,9,7,6,8,4,10,2,3] [] [] t126281 = true := by
  decide +kernel
def t126280 : CertTree := (.advance 0 2 t162745)
theorem t126280_ok : checkTreeNode 11 72 11 [1,10,9,7,6,8,4,0,2,3] [] [] t126280 = true := by
  dsimp only [t126280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162745_ok]
  decide +kernel
def t126279 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126279_ok : checkTreeNode 11 72 11 [1,0,9,7,6,8,4,0,2,3] [10] [] t126279 = true := by
  decide +kernel
def t126278 : CertTree := (.branch false t162742 [(2,t162743),(7,t162744)])
theorem t126278_ok : checkTreeNode 11 72 11 [1,9,0,7,6,8,4,0,2,3] [] [] t126278 = true := by
  dsimp only [t126278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162742_ok,t162743_ok,t162744_ok]
  decide +kernel
def t126277 : CertTree := (.branch false t162739 [(5,t162740),(7,t162741)])
theorem t126277_ok : checkTreeNode 11 72 11 [1,9,8,7,6,0,4,0,2,3] [] [] t126277 = true := by
  dsimp only [t126277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162739_ok,t162740_ok,t162741_ok]
  decide +kernel
def t126276 : CertTree := (.branch false t162736 [(2,t162737),(5,t162738)])
theorem t126276_ok : checkTreeNode 11 72 11 [1,8,0,7,6,0,4,10,2,3] [] [] t126276 = true := by
  dsimp only [t126276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162736_ok,t162737_ok,t162738_ok]
  decide +kernel
def t126275 : CertTree := (.branch false t162733 [(2,t162734),(7,t162735)])
theorem t126275_ok : checkTreeNode 11 72 11 [1,8,0,7,6,10,4,0,2,3] [] [] t126275 = true := by
  dsimp only [t126275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162733_ok,t162734_ok,t162735_ok]
  decide +kernel
def t126274 : CertTree := (.branch false t162730 [(5,t162731),(7,t162732)])
theorem t126274_ok : checkTreeNode 11 72 11 [1,8,10,7,6,0,4,0,2,3] [] [] t126274 = true := by
  dsimp only [t126274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162730_ok,t162731_ok,t162732_ok]
  decide +kernel
def t126273 : CertTree := (.branch false t162726 [(2,t162727),(5,t162728),(7,t162729)])
theorem t126273_ok : checkTreeNode 11 72 11 [1,8,0,7,6,0,4,0,2,3] [10] [] t126273 = true := by
  dsimp only [t126273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162726_ok,t162727_ok,t162728_ok,t162729_ok]
  decide +kernel
def t126272 : CertTree := (.conflictDup 3 5 7 10)
theorem t126272_ok : checkTreeNode 11 72 11 [1,0,7,9,6,8,4,10,2,3] [] [] t126272 = true := by
  decide +kernel
def t126271 : CertTree := (.conflictDup 0 3 4 7)
theorem t126271_ok : checkTreeNode 11 72 11 [1,10,7,9,6,8,4,0,2,3] [] [] t126271 = true := by
  decide +kernel
def t126270 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126270_ok : checkTreeNode 11 72 11 [1,0,7,9,6,8,4,0,2,3] [10] [] t126270 = true := by
  decide +kernel
def t126269 : CertTree := (.branch false t162723 [(3,t162724),(7,t162725)])
theorem t126269_ok : checkTreeNode 11 72 11 [1,9,7,0,6,8,4,0,2,3] [] [] t126269 = true := by
  dsimp only [t126269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162723_ok,t162724_ok,t162725_ok]
  decide +kernel
def t126268 : CertTree := (.branch false t162720 [(5,t162721),(7,t162722)])
theorem t126268_ok : checkTreeNode 11 72 11 [1,9,7,8,6,0,4,0,2,3] [] [] t126268 = true := by
  dsimp only [t126268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162720_ok,t162721_ok,t162722_ok]
  decide +kernel
def t126267 : CertTree := (.conflictDup 1 3 7 10)
theorem t126267_ok : checkTreeNode 11 72 11 [1,8,7,0,6,0,4,10,2,3] [] [] t126267 = true := by
  decide +kernel
def t126266 : CertTree := (.conflictDup 0 3 4 6)
theorem t126266_ok : checkTreeNode 11 72 11 [1,8,7,0,6,10,4,0,2,3] [] [] t126266 = true := by
  decide +kernel
def t126265 : CertTree := (.conflictDup 0 3 3 5)
theorem t126265_ok : checkTreeNode 11 72 11 [1,8,7,10,6,0,4,0,2,3] [] [] t126265 = true := by
  decide +kernel
def t126264 : CertTree := (.branch false t162716 [(3,t162717),(5,t162718),(7,t162719)])
theorem t126264_ok : checkTreeNode 11 72 11 [1,8,7,0,6,0,4,0,2,3] [10] [] t126264 = true := by
  dsimp only [t126264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162716_ok,t162717_ok,t162718_ok,t162719_ok]
  decide +kernel
def t126263 : CertTree := (.conflictDup 5 7 7 10)
theorem t126263_ok : checkTreeNode 11 72 11 [1,7,0,0,6,10,4,9,2,3] [] [] t126263 = true := by
  decide +kernel
def t126262 : CertTree := (.advance 7 9 t162715)
theorem t126262_ok : checkTreeNode 11 72 11 [1,7,0,10,6,0,4,9,2,3] [] [] t126262 = true := by
  dsimp only [t126262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162715_ok]
  decide +kernel
def t126261 : CertTree := (.conflictDup 0 3 6 10)
theorem t126261_ok : checkTreeNode 11 72 11 [1,7,10,0,6,0,4,9,2,3] [] [] t126261 = true := by
  decide +kernel
def t126260 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t126260_ok : checkTreeNode 11 72 11 [1,7,0,0,6,0,4,9,2,3] [10] [] t126260 = true := by
  decide +kernel
def t126259 : CertTree := (.conflictDup 4 6 7 10)
theorem t126259_ok : checkTreeNode 11 72 11 [1,7,0,0,6,9,4,10,2,3] [] [] t126259 = true := by
  decide +kernel
def t126258 : CertTree := (.branch false t162712 [(2,t162713),(7,t162714)])
theorem t126258_ok : checkTreeNode 11 72 11 [1,7,0,10,6,9,4,0,2,3] [] [] t126258 = true := by
  dsimp only [t126258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162712_ok,t162713_ok,t162714_ok]
  decide +kernel
def t126257 : CertTree := (.branch false t162709 [(3,t162710),(7,t162711)])
theorem t126257_ok : checkTreeNode 11 72 11 [1,7,10,0,6,9,4,0,2,3] [] [] t126257 = true := by
  dsimp only [t126257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162709_ok,t162710_ok,t162711_ok]
  decide +kernel
def t126256 : CertTree := (.branch false t162705 [(2,t162706),(3,t162707),(7,t162708)])
theorem t126256_ok : checkTreeNode 11 72 11 [1,7,0,0,6,9,4,0,2,3] [10] [] t126256 = true := by
  dsimp only [t126256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162705_ok,t162706_ok,t162707_ok,t162708_ok]
  decide +kernel
def t126255 : CertTree := (.conflictDup 3 5 7 10)
theorem t126255_ok : checkTreeNode 11 72 11 [1,7,0,9,6,0,4,10,2,3] [] [] t126255 = true := by
  decide +kernel
def t126254 : CertTree := (.branch false t162702 [(2,t162703),(7,t162704)])
theorem t126254_ok : checkTreeNode 11 72 11 [1,7,0,9,6,10,4,0,2,3] [] [] t126254 = true := by
  dsimp only [t126254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162702_ok,t162703_ok,t162704_ok]
  decide +kernel
def t126253 : CertTree := (.branch false t162699 [(5,t162700),(7,t162701)])
theorem t126253_ok : checkTreeNode 11 72 11 [1,7,10,9,6,0,4,0,2,3] [] [] t126253 = true := by
  dsimp only [t126253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162699_ok,t162700_ok,t162701_ok]
  decide +kernel
def t126252 : CertTree := (.branch false t162695 [(2,t162696),(5,t162697),(7,t162698)])
theorem t126252_ok : checkTreeNode 11 72 11 [1,7,0,9,6,0,4,0,2,3] [10] [] t126252 = true := by
  dsimp only [t126252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162695_ok,t162696_ok,t162697_ok,t162698_ok]
  decide +kernel
def t126251 : CertTree := (.conflictDup 1 3 6 9)
theorem t126251_ok : checkTreeNode 11 72 11 [1,7,9,0,6,0,4,10,2,3] [] [] t126251 = true := by
  decide +kernel
def t126250 : CertTree := (.conflictDup 1 3 4 6)
theorem t126250_ok : checkTreeNode 11 72 11 [1,7,9,0,6,10,4,0,2,3] [] [] t126250 = true := by
  decide +kernel
def t126249 : CertTree := (.conflictDup 1 3 3 5)
theorem t126249_ok : checkTreeNode 11 72 11 [1,7,9,10,6,0,4,0,2,3] [] [] t126249 = true := by
  decide +kernel
def t126248 : CertTree := (.branch false t162691 [(3,t162692),(5,t162693),(7,t162694)])
theorem t126248_ok : checkTreeNode 11 72 11 [1,7,9,0,6,0,4,0,2,3] [10] [] t126248 = true := by
  dsimp only [t126248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162691_ok,t162692_ok,t162693_ok,t162694_ok]
  decide +kernel
def t87246 : CertTree := (.conflictDup 3 5 6 9)
theorem t87246_ok : checkTreeNode 11 72 10 [1,0,0,8,7,6,4,9,2,3] [] [] t87246 = true := by
  decide +kernel
def t87245 : CertTree := (.conflictDup 2 4 4 7)
theorem t87245_ok : checkTreeNode 11 72 10 [1,0,9,8,7,6,4,0,2,3] [] [] t87245 = true := by
  decide +kernel
def t87244 : CertTree := (.conflictDup 0 2 5 7)
theorem t87244_ok : checkTreeNode 11 72 10 [1,9,0,8,7,6,4,0,2,3] [] [] t87244 = true := by
  decide +kernel
def t87243 : CertTree := (.dual 9998 [(417,p 0x2a520e290614828941079a3082),(416,p 0x1529071283094147962882)] [])
theorem t87243_ok : checkTreeNode 11 72 10 [1,0,0,8,7,6,4,0,2,3] [9] [] t87243 = true := by
  decide +kernel
def t87242 : CertTree := (.conflictDup 4 6 6 8)
theorem t87242_ok : checkTreeNode 11 72 10 [1,0,8,0,7,6,4,9,2,3] [] [] t87242 = true := by
  decide +kernel
def t87241 : CertTree := (.conflictDup 2 4 4 7)
theorem t87241_ok : checkTreeNode 11 72 10 [1,0,8,9,7,6,4,0,2,3] [] [] t87241 = true := by
  decide +kernel
def t87240 : CertTree := (.conflictDup 0 2 5 7)
theorem t87240_ok : checkTreeNode 11 72 10 [1,9,8,0,7,6,4,0,2,3] [] [] t87240 = true := by
  decide +kernel
def t87239 : CertTree := (.dual 9998 [(517,p 0x2a520e290612828f1c83162882),(862,p 0xa92838b10830e1882),(1207,p 0x10840a1082)] [])
theorem t87239_ok : checkTreeNode 11 72 10 [1,0,8,0,7,6,4,0,2,3] [9] [] t87239 = true := by
  decide +kernel
def t87238 : CertTree := (.advance 5 7 t126294)
theorem t87238_ok : checkTreeNode 11 72 10 [1,8,0,0,7,6,4,0,2,3] [] [] t87238 = true := by
  dsimp only [t87238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126294_ok]
  decide +kernel
def t87237 : CertTree := (.conflictDup 4 6 7 10)
theorem t87237_ok : checkTreeNode 11 72 10 [1,0,0,7,8,6,4,9,2,3] [] [] t87237 = true := by
  decide +kernel
def t87236 : CertTree := (.advance 5 7 t126293)
theorem t87236_ok : checkTreeNode 11 72 10 [1,0,9,7,8,6,4,0,2,3] [] [] t87236 = true := by
  dsimp only [t87236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126293_ok]
  decide +kernel
def t87235 : CertTree := (.conflictDup 0 2 5 7)
theorem t87235_ok : checkTreeNode 11 72 10 [1,9,0,7,8,6,4,0,2,3] [] [] t87235 = true := by
  decide +kernel
def t87234 : CertTree := (.dual 10000 [(909,p 0x1529071483094147922082),(1818,p 0x38a1082),(455,p 0xa1082)] [])
theorem t87234_ok : checkTreeNode 11 72 10 [1,0,0,7,8,6,4,0,2,3] [9] [] t87234 = true := by
  decide +kernel
def t87233 : CertTree := (.conflictDup 2 4 6 9)
theorem t87233_ok : checkTreeNode 11 72 10 [1,0,8,7,0,6,4,9,2,3] [] [] t87233 = true := by
  decide +kernel
def t87232 : CertTree := (.conflictDup 2 4 4 6)
theorem t87232_ok : checkTreeNode 11 72 10 [1,0,8,7,9,6,4,0,2,3] [] [] t87232 = true := by
  decide +kernel
def t87231 : CertTree := (.conflictDup 0 2 5 7)
theorem t87231_ok : checkTreeNode 11 72 10 [1,9,8,7,0,6,4,0,2,3] [] [] t87231 = true := by
  decide +kernel
def t87230 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t87230_ok : checkTreeNode 11 72 10 [1,0,8,7,0,6,4,0,2,3] [9] [] t87230 = true := by
  decide +kernel
def t87229 : CertTree := (.advance 5 7 t126292)
theorem t87229_ok : checkTreeNode 11 72 10 [1,8,0,7,0,6,4,0,2,3] [] [] t87229 = true := by
  dsimp only [t87229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126292_ok]
  decide +kernel
def t87228 : CertTree := (.conflictDup 4 6 7 10)
theorem t87228_ok : checkTreeNode 11 72 10 [1,0,7,0,8,6,4,9,2,3] [] [] t87228 = true := by
  decide +kernel
def t87227 : CertTree := (.advance 5 7 t126291)
theorem t87227_ok : checkTreeNode 11 72 10 [1,0,7,9,8,6,4,0,2,3] [] [] t87227 = true := by
  dsimp only [t87227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126291_ok]
  decide +kernel
def t87226 : CertTree := (.conflictDup 0 2 5 7)
theorem t87226_ok : checkTreeNode 11 72 10 [1,9,7,0,8,6,4,0,2,3] [] [] t87226 = true := by
  decide +kernel
def t87225 : CertTree := (.dual 9998 [(517,p 0x2a520e290612828f1c83162882),(862,p 0xa92838b10830e1882),(1207,p 0x10840a1082)] [])
theorem t87225_ok : checkTreeNode 11 72 10 [1,0,7,0,8,6,4,0,2,3] [9] [] t87225 = true := by
  decide +kernel
def t87224 : CertTree := (.conflictDup 2 4 6 9)
theorem t87224_ok : checkTreeNode 11 72 10 [1,0,7,8,0,6,4,9,2,3] [] [] t87224 = true := by
  decide +kernel
def t87223 : CertTree := (.conflictDup 2 4 4 6)
theorem t87223_ok : checkTreeNode 11 72 10 [1,0,7,8,9,6,4,0,2,3] [] [] t87223 = true := by
  decide +kernel
def t87222 : CertTree := (.conflictDup 0 2 5 7)
theorem t87222_ok : checkTreeNode 11 72 10 [1,9,7,8,0,6,4,0,2,3] [] [] t87222 = true := by
  decide +kernel
def t87221 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t87221_ok : checkTreeNode 11 72 10 [1,0,7,8,0,6,4,0,2,3] [9] [] t87221 = true := by
  decide +kernel
def t87220 : CertTree := (.advance 5 7 t126290)
theorem t87220_ok : checkTreeNode 11 72 10 [1,8,7,0,0,6,4,0,2,3] [] [] t87220 = true := by
  dsimp only [t87220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126290_ok]
  decide +kernel
def t87219 : CertTree := (.dual 10000 [(909,p 0x3cd24418820c2),(909,p 0x69218c6),(3637,p 0x59218c6)] [])
theorem t87219_ok : checkTreeNode 11 72 10 [1,7,0,0,0,6,4,9,2,3] [] [] t87219 = true := by
  decide +kernel
def t87218 : CertTree := (.advance 5 7 t126289)
theorem t87218_ok : checkTreeNode 11 72 10 [1,7,0,0,9,6,4,0,2,3] [] [] t87218 = true := by
  dsimp only [t87218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126289_ok]
  decide +kernel
def t87217 : CertTree := (.advance 5 7 t126288)
theorem t87217_ok : checkTreeNode 11 72 10 [1,7,0,9,0,6,4,0,2,3] [] [] t87217 = true := by
  dsimp only [t87217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126288_ok]
  decide +kernel
def t87216 : CertTree := (.advance 5 7 t126287)
theorem t87216_ok : checkTreeNode 11 72 10 [1,7,9,0,0,6,4,0,2,3] [] [] t87216 = true := by
  dsimp only [t87216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126287_ok]
  decide +kernel
def t87215 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cd24418820c2),(909,p 0x942069218c6),(3637,p 0x59218c6)] [])
theorem t87215_ok : checkTreeNode 11 72 10 [1,7,0,0,0,6,4,0,2,3] [9] [] t87215 = true := by
  decide +kernel
def t87214 : CertTree := (.conflictDup 3 5 7 10)
theorem t87214_ok : checkTreeNode 11 72 10 [1,0,0,8,6,7,4,9,2,3] [] [] t87214 = true := by
  decide +kernel
def t87213 : CertTree := (.conflictDup 2 4 4 7)
theorem t87213_ok : checkTreeNode 11 72 10 [1,0,9,8,6,7,4,0,2,3] [] [] t87213 = true := by
  decide +kernel
def t87212 : CertTree := (.advance 0 2 t126286)
theorem t87212_ok : checkTreeNode 11 72 10 [1,9,0,8,6,7,4,0,2,3] [] [] t87212 = true := by
  dsimp only [t87212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126286_ok]
  decide +kernel
def t87211 : CertTree := (.dual 9998 [(417,p 0x2a520e290614828941079a3082),(416,p 0x1529071283094147962882)] [])
theorem t87211_ok : checkTreeNode 11 72 10 [1,0,0,8,6,7,4,0,2,3] [9] [] t87211 = true := by
  decide +kernel
def t87210 : CertTree := (.conflictDup 5 7 7 9)
theorem t87210_ok : checkTreeNode 11 72 10 [1,0,8,0,6,7,4,9,2,3] [] [] t87210 = true := by
  decide +kernel
def t87209 : CertTree := (.conflictDup 2 4 4 7)
theorem t87209_ok : checkTreeNode 11 72 10 [1,0,8,9,6,7,4,0,2,3] [] [] t87209 = true := by
  decide +kernel
def t87208 : CertTree := (.conflictDup 1 3 4 7)
theorem t87208_ok : checkTreeNode 11 72 10 [1,9,8,0,6,7,4,0,2,3] [] [] t87208 = true := by
  decide +kernel
def t87207 : CertTree := (.dual 9998 [(517,p 0x2a520e290612828f1c83162882),(862,p 0xa92838b10830e1882),(1207,p 0x10840a1082)] [])
theorem t87207_ok : checkTreeNode 11 72 10 [1,0,8,0,6,7,4,0,2,3] [9] [] t87207 = true := by
  decide +kernel
def t87206 : CertTree := (.branch false t126282 [(2,t126283),(3,t126284),(7,t126285)])
theorem t87206_ok : checkTreeNode 11 72 10 [1,8,0,0,6,7,4,0,2,3] [] [] t87206 = true := by
  dsimp only [t87206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126282_ok,t126283_ok,t126284_ok,t126285_ok]
  decide +kernel
def t87205 : CertTree := (.conflictDup 4 6 7 10)
theorem t87205_ok : checkTreeNode 11 72 10 [1,0,0,7,6,8,4,9,2,3] [] [] t87205 = true := by
  decide +kernel
def t87204 : CertTree := (.branch false t126279 [(1,t126280),(7,t126281)])
theorem t87204_ok : checkTreeNode 11 72 10 [1,0,9,7,6,8,4,0,2,3] [] [] t87204 = true := by
  dsimp only [t87204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126279_ok,t126280_ok,t126281_ok]
  decide +kernel
def t87203 : CertTree := (.advance 0 2 t126278)
theorem t87203_ok : checkTreeNode 11 72 10 [1,9,0,7,6,8,4,0,2,3] [] [] t87203 = true := by
  dsimp only [t87203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126278_ok]
  decide +kernel
def t87202 : CertTree := (.dual 10000 [(909,p 0x1529071483094147922082),(1818,p 0x38a1082),(455,p 0xa1082)] [])
theorem t87202_ok : checkTreeNode 11 72 10 [1,0,0,7,6,8,4,0,2,3] [9] [] t87202 = true := by
  decide +kernel
def t87201 : CertTree := (.conflictDup 2 4 6 9)
theorem t87201_ok : checkTreeNode 11 72 10 [1,0,8,7,6,0,4,9,2,3] [] [] t87201 = true := by
  decide +kernel
def t87200 : CertTree := (.conflictDup 3 5 5 7)
theorem t87200_ok : checkTreeNode 11 72 10 [1,0,8,7,6,9,4,0,2,3] [] [] t87200 = true := by
  decide +kernel
def t87199 : CertTree := (.advance 0 2 t126277)
theorem t87199_ok : checkTreeNode 11 72 10 [1,9,8,7,6,0,4,0,2,3] [] [] t87199 = true := by
  dsimp only [t87199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126277_ok]
  decide +kernel
def t87198 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t87198_ok : checkTreeNode 11 72 10 [1,0,8,7,6,0,4,0,2,3] [9] [] t87198 = true := by
  decide +kernel
def t87197 : CertTree := (.branch false t126273 [(2,t126274),(5,t126275),(7,t126276)])
theorem t87197_ok : checkTreeNode 11 72 10 [1,8,0,7,6,0,4,0,2,3] [] [] t87197 = true := by
  dsimp only [t87197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126273_ok,t126274_ok,t126275_ok,t126276_ok]
  decide +kernel
def t87196 : CertTree := (.conflictDup 4 6 7 10)
theorem t87196_ok : checkTreeNode 11 72 10 [1,0,7,0,6,8,4,9,2,3] [] [] t87196 = true := by
  decide +kernel
def t87195 : CertTree := (.branch false t126270 [(1,t126271),(7,t126272)])
theorem t87195_ok : checkTreeNode 11 72 10 [1,0,7,9,6,8,4,0,2,3] [] [] t87195 = true := by
  dsimp only [t87195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126270_ok,t126271_ok,t126272_ok]
  decide +kernel
def t87194 : CertTree := (.advance 0 2 t126269)
theorem t87194_ok : checkTreeNode 11 72 10 [1,9,7,0,6,8,4,0,2,3] [] [] t87194 = true := by
  dsimp only [t87194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126269_ok]
  decide +kernel
def t87193 : CertTree := (.dual 9998 [(517,p 0x2a520e290612828f1c83162882),(862,p 0xa92838b10830e1882),(1207,p 0x10840a1082)] [])
theorem t87193_ok : checkTreeNode 11 72 10 [1,0,7,0,6,8,4,0,2,3] [9] [] t87193 = true := by
  decide +kernel
def t87192 : CertTree := (.conflictDup 3 5 7 10)
theorem t87192_ok : checkTreeNode 11 72 10 [1,0,7,8,6,0,4,9,2,3] [] [] t87192 = true := by
  decide +kernel
def t87191 : CertTree := (.conflictDup 2 4 4 6)
theorem t87191_ok : checkTreeNode 11 72 10 [1,0,7,8,6,9,4,0,2,3] [] [] t87191 = true := by
  decide +kernel
def t87190 : CertTree := (.advance 0 2 t126268)
theorem t87190_ok : checkTreeNode 11 72 10 [1,9,7,8,6,0,4,0,2,3] [] [] t87190 = true := by
  dsimp only [t87190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126268_ok]
  decide +kernel
def t87189 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t87189_ok : checkTreeNode 11 72 10 [1,0,7,8,6,0,4,0,2,3] [9] [] t87189 = true := by
  decide +kernel
def t87188 : CertTree := (.branch false t126264 [(3,t126265),(5,t126266),(7,t126267)])
theorem t87188_ok : checkTreeNode 11 72 10 [1,8,7,0,6,0,4,0,2,3] [] [] t87188 = true := by
  dsimp only [t87188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126264_ok,t126265_ok,t126266_ok,t126267_ok]
  decide +kernel
def t87187 : CertTree := (.branch false t126260 [(2,t126261),(3,t126262),(5,t126263)])
theorem t87187_ok : checkTreeNode 11 72 10 [1,7,0,0,6,0,4,9,2,3] [] [] t87187 = true := by
  dsimp only [t87187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126260_ok,t126261_ok,t126262_ok,t126263_ok]
  decide +kernel
def t87186 : CertTree := (.branch false t126256 [(2,t126257),(3,t126258),(7,t126259)])
theorem t87186_ok : checkTreeNode 11 72 10 [1,7,0,0,6,9,4,0,2,3] [] [] t87186 = true := by
  dsimp only [t87186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126256_ok,t126257_ok,t126258_ok,t126259_ok]
  decide +kernel
def t87185 : CertTree := (.branch false t126252 [(2,t126253),(5,t126254),(7,t126255)])
theorem t87185_ok : checkTreeNode 11 72 10 [1,7,0,9,6,0,4,0,2,3] [] [] t87185 = true := by
  dsimp only [t87185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126252_ok,t126253_ok,t126254_ok,t126255_ok]
  decide +kernel
def t87184 : CertTree := (.branch false t126248 [(3,t126249),(5,t126250),(7,t126251)])
theorem t87184_ok : checkTreeNode 11 72 10 [1,7,9,0,6,0,4,0,2,3] [] [] t87184 = true := by
  dsimp only [t87184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126248_ok,t126249_ok,t126250_ok,t126251_ok]
  decide +kernel
def t87183 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b24318818c2),(3333,p 0x18c61218c6)] [])
theorem t87183_ok : checkTreeNode 11 72 10 [1,7,0,0,6,0,4,0,2,3] [9] [] t87183 = true := by
  decide +kernel
def t52365 : CertTree := (.conflictDup 4 6 7 10)
theorem t52365_ok : checkTreeNode 11 72 9 [1,0,0,0,7,6,4,8,2,3] [] [] t52365 = true := by
  decide +kernel
def t52364 : CertTree := (.branch false t87243 [(1,t87244),(2,t87245),(7,t87246)])
theorem t52364_ok : checkTreeNode 11 72 9 [1,0,0,8,7,6,4,0,2,3] [] [] t52364 = true := by
  dsimp only [t52364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87243_ok,t87244_ok,t87245_ok,t87246_ok]
  decide +kernel
def t52363 : CertTree := (.branch false t87239 [(1,t87240),(3,t87241),(7,t87242)])
theorem t52363_ok : checkTreeNode 11 72 9 [1,0,8,0,7,6,4,0,2,3] [] [] t52363 = true := by
  dsimp only [t52363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87239_ok,t87240_ok,t87241_ok,t87242_ok]
  decide +kernel
def t52362 : CertTree := (.advance 0 2 t87238)
theorem t52362_ok : checkTreeNode 11 72 9 [1,8,0,0,7,6,4,0,2,3] [] [] t52362 = true := by
  dsimp only [t52362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87238_ok]
  decide +kernel
def t52361 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t52361_ok : checkTreeNode 11 72 9 [1,0,0,0,7,6,4,0,2,3] [8] [] t52361 = true := by
  decide +kernel
def t52360 : CertTree := (.conflictDup 5 7 7 9)
theorem t52360_ok : checkTreeNode 11 72 9 [1,0,0,7,0,6,4,8,2,3] [] [] t52360 = true := by
  decide +kernel
def t52359 : CertTree := (.branch false t87234 [(1,t87235),(2,t87236),(7,t87237)])
theorem t52359_ok : checkTreeNode 11 72 9 [1,0,0,7,8,6,4,0,2,3] [] [] t52359 = true := by
  dsimp only [t52359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87234_ok,t87235_ok,t87236_ok,t87237_ok]
  decide +kernel
def t52358 : CertTree := (.branch false t87230 [(1,t87231),(4,t87232),(7,t87233)])
theorem t52358_ok : checkTreeNode 11 72 9 [1,0,8,7,0,6,4,0,2,3] [] [] t52358 = true := by
  dsimp only [t52358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87230_ok,t87231_ok,t87232_ok,t87233_ok]
  decide +kernel
def t52357 : CertTree := (.advance 0 2 t87229)
theorem t52357_ok : checkTreeNode 11 72 9 [1,8,0,7,0,6,4,0,2,3] [] [] t52357 = true := by
  dsimp only [t52357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87229_ok]
  decide +kernel
def t52356 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t52356_ok : checkTreeNode 11 72 9 [1,0,0,7,0,6,4,0,2,3] [8] [] t52356 = true := by
  decide +kernel
def t52355 : CertTree := (.conflictDup 5 7 7 9)
theorem t52355_ok : checkTreeNode 11 72 9 [1,0,7,0,0,6,4,8,2,3] [] [] t52355 = true := by
  decide +kernel
def t52354 : CertTree := (.branch false t87225 [(1,t87226),(3,t87227),(7,t87228)])
theorem t52354_ok : checkTreeNode 11 72 9 [1,0,7,0,8,6,4,0,2,3] [] [] t52354 = true := by
  dsimp only [t52354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87225_ok,t87226_ok,t87227_ok,t87228_ok]
  decide +kernel
def t52353 : CertTree := (.branch false t87221 [(1,t87222),(4,t87223),(7,t87224)])
theorem t52353_ok : checkTreeNode 11 72 9 [1,0,7,8,0,6,4,0,2,3] [] [] t52353 = true := by
  dsimp only [t52353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87221_ok,t87222_ok,t87223_ok,t87224_ok]
  decide +kernel
def t52352 : CertTree := (.advance 0 2 t87220)
theorem t52352_ok : checkTreeNode 11 72 9 [1,8,7,0,0,6,4,0,2,3] [] [] t52352 = true := by
  dsimp only [t52352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87220_ok]
  decide +kernel
def t52351 : CertTree := (.dual 5000 [(347,p 0x54a41c520c44f1883122082),(139,p 0x54a41c520c3cd1483122082),(139,p 0x12840d10840e1882),(764,p 0xb10840a1082)] [])
theorem t52351_ok : checkTreeNode 11 72 9 [1,0,7,0,0,6,4,0,2,3] [8] [] t52351 = true := by
  decide +kernel
def t52350 : CertTree := (.branch false t87215 [(2,t87216),(3,t87217),(4,t87218),(7,t87219)])
theorem t52350_ok : checkTreeNode 11 72 9 [1,7,0,0,0,6,4,0,2,3] [] [] t52350 = true := by
  dsimp only [t52350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87215_ok,t87216_ok,t87217_ok,t87218_ok,t87219_ok]
  decide +kernel
def t52349 : CertTree := (.conflictDup 4 6 7 10)
theorem t52349_ok : checkTreeNode 11 72 9 [1,0,0,0,6,7,4,8,2,3] [] [] t52349 = true := by
  decide +kernel
def t52348 : CertTree := (.branch false t87211 [(1,t87212),(2,t87213),(7,t87214)])
theorem t52348_ok : checkTreeNode 11 72 9 [1,0,0,8,6,7,4,0,2,3] [] [] t52348 = true := by
  dsimp only [t52348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87211_ok,t87212_ok,t87213_ok,t87214_ok]
  decide +kernel
def t52347 : CertTree := (.branch false t87207 [(1,t87208),(3,t87209),(7,t87210)])
theorem t52347_ok : checkTreeNode 11 72 9 [1,0,8,0,6,7,4,0,2,3] [] [] t52347 = true := by
  dsimp only [t52347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87207_ok,t87208_ok,t87209_ok,t87210_ok]
  decide +kernel
def t52346 : CertTree := (.advance 0 2 t87206)
theorem t52346_ok : checkTreeNode 11 72 9 [1,8,0,0,6,7,4,0,2,3] [] [] t52346 = true := by
  dsimp only [t52346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87206_ok]
  decide +kernel
def t52345 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t52345_ok : checkTreeNode 11 72 9 [1,0,0,0,6,7,4,0,2,3] [8] [] t52345 = true := by
  decide +kernel
def t52344 : CertTree := (.conflictDup 3 5 7 10)
theorem t52344_ok : checkTreeNode 11 72 9 [1,0,0,7,6,0,4,8,2,3] [] [] t52344 = true := by
  decide +kernel
def t52343 : CertTree := (.branch false t87202 [(1,t87203),(2,t87204),(7,t87205)])
theorem t52343_ok : checkTreeNode 11 72 9 [1,0,0,7,6,8,4,0,2,3] [] [] t52343 = true := by
  dsimp only [t52343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87202_ok,t87203_ok,t87204_ok,t87205_ok]
  decide +kernel
def t52342 : CertTree := (.branch false t87198 [(1,t87199),(5,t87200),(7,t87201)])
theorem t52342_ok : checkTreeNode 11 72 9 [1,0,8,7,6,0,4,0,2,3] [] [] t52342 = true := by
  dsimp only [t52342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87198_ok,t87199_ok,t87200_ok,t87201_ok]
  decide +kernel
def t52341 : CertTree := (.advance 0 2 t87197)
theorem t52341_ok : checkTreeNode 11 72 9 [1,8,0,7,6,0,4,0,2,3] [] [] t52341 = true := by
  dsimp only [t52341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87197_ok]
  decide +kernel
def t52340 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t52340_ok : checkTreeNode 11 72 9 [1,0,0,7,6,0,4,0,2,3] [8] [] t52340 = true := by
  decide +kernel
def t52339 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t52339_ok : checkTreeNode 11 72 9 [1,0,7,0,6,0,4,8,2,3] [] [] t52339 = true := by
  decide +kernel
def t52338 : CertTree := (.branch false t87193 [(1,t87194),(3,t87195),(7,t87196)])
theorem t52338_ok : checkTreeNode 11 72 9 [1,0,7,0,6,8,4,0,2,3] [] [] t52338 = true := by
  dsimp only [t52338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87193_ok,t87194_ok,t87195_ok,t87196_ok]
  decide +kernel
def t52337 : CertTree := (.branch false t87189 [(1,t87190),(5,t87191),(7,t87192)])
theorem t52337_ok : checkTreeNode 11 72 9 [1,0,7,8,6,0,4,0,2,3] [] [] t52337 = true := by
  dsimp only [t52337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87189_ok,t87190_ok,t87191_ok,t87192_ok]
  decide +kernel
def t52336 : CertTree := (.advance 0 2 t87188)
theorem t52336_ok : checkTreeNode 11 72 9 [1,8,7,0,6,0,4,0,2,3] [] [] t52336 = true := by
  dsimp only [t52336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87188_ok]
  decide +kernel
def t52335 : CertTree := (.dual 10000 [(333,p 0x54a41ca90628f1883162882),(1334,p 0x54941c78e628b14830e1882),(1000,p 0x318c10840a1082)] [])
theorem t52335_ok : checkTreeNode 11 72 9 [1,0,7,0,6,0,4,0,2,3] [8] [] t52335 = true := by
  decide +kernel
def t52334 : CertTree := (.branch false t87183 [(2,t87184),(3,t87185),(5,t87186),(7,t87187)])
theorem t52334_ok : checkTreeNode 11 72 9 [1,7,0,0,6,0,4,0,2,3] [] [] t52334 = true := by
  dsimp only [t52334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87183_ok,t87184_ok,t87185_ok,t87186_ok,t87187_ok]
  decide +kernel
def t26827 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t26827_ok : checkTreeNode 11 72 8 [1,0,0,0,0,6,4,7,2,3] [] [] t26827 = true := by
  decide +kernel
def t26826 : CertTree := (.branch false t52361 [(1,t52362),(2,t52363),(3,t52364),(7,t52365)])
theorem t26826_ok : checkTreeNode 11 72 8 [1,0,0,0,7,6,4,0,2,3] [] [] t26826 = true := by
  dsimp only [t26826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52361_ok,t52362_ok,t52363_ok,t52364_ok,t52365_ok]
  decide +kernel
def t26825 : CertTree := (.branch false t52356 [(1,t52357),(2,t52358),(4,t52359),(7,t52360)])
theorem t26825_ok : checkTreeNode 11 72 8 [1,0,0,7,0,6,4,0,2,3] [] [] t26825 = true := by
  dsimp only [t26825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52356_ok,t52357_ok,t52358_ok,t52359_ok,t52360_ok]
  decide +kernel
def t26824 : CertTree := (.branch false t52351 [(1,t52352),(3,t52353),(4,t52354),(7,t52355)])
theorem t26824_ok : checkTreeNode 11 72 8 [1,0,7,0,0,6,4,0,2,3] [] [] t26824 = true := by
  dsimp only [t26824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52351_ok,t52352_ok,t52353_ok,t52354_ok,t52355_ok]
  decide +kernel
def t26823 : CertTree := (.advance 0 2 t52350)
theorem t26823_ok : checkTreeNode 11 72 8 [1,7,0,0,0,6,4,0,2,3] [] [] t26823 = true := by
  dsimp only [t26823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52350_ok]
  decide +kernel
def t26822 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t26822_ok : checkTreeNode 11 72 8 [1,0,0,0,0,6,4,0,2,3] [7] [] t26822 = true := by
  decide +kernel
def t26821 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t26821_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,4,7,2,3] [] [] t26821 = true := by
  decide +kernel
def t26820 : CertTree := (.branch false t52345 [(1,t52346),(2,t52347),(3,t52348),(7,t52349)])
theorem t26820_ok : checkTreeNode 11 72 8 [1,0,0,0,6,7,4,0,2,3] [] [] t26820 = true := by
  dsimp only [t26820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52345_ok,t52346_ok,t52347_ok,t52348_ok,t52349_ok]
  decide +kernel
def t26819 : CertTree := (.branch false t52340 [(1,t52341),(2,t52342),(5,t52343),(7,t52344)])
theorem t26819_ok : checkTreeNode 11 72 8 [1,0,0,7,6,0,4,0,2,3] [] [] t26819 = true := by
  dsimp only [t26819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52340_ok,t52341_ok,t52342_ok,t52343_ok,t52344_ok]
  decide +kernel
def t26818 : CertTree := (.branch false t52335 [(1,t52336),(3,t52337),(5,t52338),(7,t52339)])
theorem t26818_ok : checkTreeNode 11 72 8 [1,0,7,0,6,0,4,0,2,3] [] [] t26818 = true := by
  dsimp only [t26818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52335_ok,t52336_ok,t52337_ok,t52338_ok,t52339_ok]
  decide +kernel
def t26817 : CertTree := (.advance 0 2 t52334)
theorem t26817_ok : checkTreeNode 11 72 8 [1,7,0,0,6,0,4,0,2,3] [] [] t26817 = true := by
  dsimp only [t26817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52334_ok]
  decide +kernel
def t26816 : CertTree := (.dual 9999 [(769,p 0xa9483911cc51a5922082),(769,p 0xa94838f1cc51a58e1882),(770,p 0x1cc61238a1082)] [])
theorem t26816_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,4,0,2,3] [7] [] t26816 = true := by
  decide +kernel
def t11060 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t11060_ok : checkTreeNode 11 72 7 [1,3,5,6,0,0,0,0,0,2] [] [] t11060 = true := by
  decide +kernel
def t11059 : CertTree := (.dual 8 [(1,p 0x2aaaa89e68a41842082102),(1,p 0x2a89e69a2108)] [])
theorem t11059_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,0,0,0,2] [6] [] t11059 = true := by
  decide +kernel
def t11049 : CertTree := (.dual 10000 [(833,p 0x2279658e1882),(834,p 0x1e69648e1882),(833,p 0x1e59648a1082),(833,p 0x1e59638a1082)] [])
theorem t11049_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,4,6,2,3] [] [] t11049 = true := by
  decide +kernel
def t11048 : CertTree := (.branch false t26822 [(1,t26823),(2,t26824),(3,t26825),(4,t26826),(7,t26827)])
theorem t11048_ok : checkTreeNode 11 72 7 [1,0,0,0,0,6,4,0,2,3] [] [] t11048 = true := by
  dsimp only [t11048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26822_ok,t26823_ok,t26824_ok,t26825_ok,t26826_ok,t26827_ok]
  decide +kernel
def t11047 : CertTree := (.branch false t26816 [(1,t26817),(2,t26818),(3,t26819),(5,t26820),(7,t26821)])
theorem t11047_ok : checkTreeNode 11 72 7 [1,0,0,0,6,0,4,0,2,3] [] [] t11047 = true := by
  dsimp only [t11047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26816_ok,t26817_ok,t26818_ok,t26819_ok,t26820_ok,t26821_ok]
  decide +kernel
end Pure11L72
