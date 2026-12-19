import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220570 : CertTree := (.conflictDup 0 3 7 10)
theorem t220570_ok : checkTreeNode 11 72 15 [1,3,14,2,8,13,9,6,5,7] [] [] t220570 = true := by
  decide +kernel
def t220569 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220569_ok : checkTreeNode 11 72 15 [1,3,0,2,8,13,9,6,5,7] [14] [] t220569 = true := by
  decide +kernel
def t220568 : CertTree := (.conflictDup 0 4 7 10)
theorem t220568_ok : checkTreeNode 11 72 15 [1,3,14,2,9,6,10,8,5,7] [] [] t220568 = true := by
  decide +kernel
def t220567 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220567_ok : checkTreeNode 11 72 15 [1,3,0,2,9,6,10,8,5,7] [14] [] t220567 = true := by
  decide +kernel
def t208274 : CertTree := (.branch false t220569 [(2,t220570)])
theorem t208274_ok : checkTreeNode 11 72 14 [1,3,0,2,8,13,9,6,5,7] [] [] t208274 = true := by
  dsimp only [t208274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220569_ok,t220570_ok]
  decide +kernel
def t208273 : CertTree := (.conflictDup 1 4 7 10)
theorem t208273_ok : checkTreeNode 11 72 14 [1,3,13,2,8,0,9,6,5,7] [] [] t208273 = true := by
  decide +kernel
def t208272 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208272_ok : checkTreeNode 11 72 14 [1,3,0,2,8,0,9,6,5,7] [13] [] t208272 = true := by
  decide +kernel
def t208271 : CertTree := (.conflictDup 3 6 6 8)
theorem t208271_ok : checkTreeNode 11 72 14 [1,3,0,2,8,9,13,6,5,7] [] [] t208271 = true := by
  decide +kernel
def t208270 : CertTree := (.conflictDup 1 4 7 10)
theorem t208270_ok : checkTreeNode 11 72 14 [1,3,13,2,8,9,0,6,5,7] [] [] t208270 = true := by
  decide +kernel
def t208269 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t208269_ok : checkTreeNode 11 72 14 [1,3,0,2,8,9,0,6,5,7] [13] [] t208269 = true := by
  decide +kernel
def t208268 : CertTree := (.conflictDup 2 5 6 9)
theorem t208268_ok : checkTreeNode 11 72 14 [1,3,13,2,8,7,12,6,5,9] [] [] t208268 = true := by
  decide +kernel
def t208267 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208267_ok : checkTreeNode 11 72 14 [1,3,0,2,8,7,12,6,5,9] [13] [] t208267 = true := by
  decide +kernel
def t208266 : CertTree := (.conflictDup 2 4 7 9)
theorem t208266_ok : checkTreeNode 11 72 14 [1,3,13,2,9,8,6,10,5,7] [] [] t208266 = true := by
  decide +kernel
def t208265 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208265_ok : checkTreeNode 11 72 14 [1,3,0,2,9,8,6,10,5,7] [13] [] t208265 = true := by
  decide +kernel
def t208264 : CertTree := (.branch false t220567 [(2,t220568)])
theorem t208264_ok : checkTreeNode 11 72 14 [1,3,0,2,9,6,10,8,5,7] [] [] t208264 = true := by
  dsimp only [t208264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220567_ok,t220568_ok]
  decide +kernel
def t208263 : CertTree := (.conflictDup 1 3 7 9)
theorem t208263_ok : checkTreeNode 11 72 14 [1,3,13,2,6,9,10,11,5,7] [] [] t208263 = true := by
  decide +kernel
def t208262 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208262_ok : checkTreeNode 11 72 14 [1,3,0,2,6,9,10,11,5,7] [13] [] t208262 = true := by
  decide +kernel
def t185032 : CertTree := (.branch false t208272 [(2,t208273),(5,t208274)])
theorem t185032_ok : checkTreeNode 11 72 13 [1,3,0,2,8,0,9,6,5,7] [] [] t185032 = true := by
  dsimp only [t185032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208272_ok,t208273_ok,t208274_ok]
  decide +kernel
def t185031 : CertTree := (.branch false t208269 [(2,t208270),(6,t208271)])
theorem t185031_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,0,6,5,7] [] [] t185031 = true := by
  dsimp only [t185031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208269_ok,t208270_ok,t208271_ok]
  decide +kernel
def t185030 : CertTree := (.branch false t208267 [(2,t208268)])
theorem t185030_ok : checkTreeNode 11 72 13 [1,3,0,2,8,7,12,6,5,9] [] [] t185030 = true := by
  dsimp only [t185030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208267_ok,t208268_ok]
  decide +kernel
def t185029 : CertTree := (.conflictDup 2 4 8 10)
theorem t185029_ok : checkTreeNode 11 72 13 [1,3,12,2,8,7,0,6,5,9] [] [] t185029 = true := by
  decide +kernel
def t185028 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185028_ok : checkTreeNode 11 72 13 [1,3,0,2,8,7,0,6,5,9] [12] [] t185028 = true := by
  decide +kernel
def t185027 : CertTree := (.conflictDup 4 6 7 10)
theorem t185027_ok : checkTreeNode 11 72 13 [1,3,0,2,7,12,10,6,5,8] [] [] t185027 = true := by
  decide +kernel
def t185026 : CertTree := (.conflictDup 2 5 6 9)
theorem t185026_ok : checkTreeNode 11 72 13 [1,3,12,2,7,0,10,6,5,8] [] [] t185026 = true := by
  decide +kernel
def t185025 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185025_ok : checkTreeNode 11 72 13 [1,3,0,2,7,0,10,6,5,8] [12] [] t185025 = true := by
  decide +kernel
def t185024 : CertTree := (.branch false t208265 [(2,t208266)])
theorem t185024_ok : checkTreeNode 11 72 13 [1,3,0,2,9,8,6,10,5,7] [] [] t185024 = true := by
  dsimp only [t185024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208265_ok,t208266_ok]
  decide +kernel
def t185023 : CertTree := (.conflictDup 1 3 7 9)
theorem t185023_ok : checkTreeNode 11 72 13 [1,3,12,2,7,11,6,10,5,8] [] [] t185023 = true := by
  decide +kernel
def t185022 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185022_ok : checkTreeNode 11 72 13 [1,3,0,2,7,11,6,10,5,8] [12] [] t185022 = true := by
  decide +kernel
def t185021 : CertTree := (.advance 7 9 t208264)
theorem t185021_ok : checkTreeNode 11 72 13 [1,3,0,2,9,6,10,8,5,7] [] [] t185021 = true := by
  dsimp only [t185021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208264_ok]
  decide +kernel
def t185020 : CertTree := (.branch false t208262 [(2,t208263)])
theorem t185020_ok : checkTreeNode 11 72 13 [1,3,0,2,6,9,10,11,5,7] [] [] t185020 = true := by
  dsimp only [t185020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208262_ok,t208263_ok]
  decide +kernel
def t153135 : CertTree := (.advance 8 10 t185032)
theorem t153135_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,9,6,5,7] [] [] t153135 = true := by
  dsimp only [t153135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185032_ok]
  decide +kernel
def t153134 : CertTree := (.advance 8 10 t185031)
theorem t153134_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,0,6,5,7] [] [] t153134 = true := by
  dsimp only [t153134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185031_ok]
  decide +kernel
def t153133 : CertTree := (.branch false t185028 [(2,t185029),(6,t185030)])
theorem t153133_ok : checkTreeNode 11 72 12 [1,3,0,2,8,7,0,6,5,9] [] [] t153133 = true := by
  dsimp only [t153133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185028_ok,t185029_ok,t185030_ok]
  decide +kernel
def t153132 : CertTree := (.branch false t185025 [(2,t185026),(5,t185027)])
theorem t153132_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,10,6,5,8] [] [] t153132 = true := by
  dsimp only [t153132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185025_ok,t185026_ok,t185027_ok]
  decide +kernel
def t153131 : CertTree := (.advance 8 10 t185024)
theorem t153131_ok : checkTreeNode 11 72 12 [1,3,0,2,9,8,6,10,5,7] [] [] t153131 = true := by
  dsimp only [t153131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185024_ok]
  decide +kernel
def t153130 : CertTree := (.conflictDup 3 6 7 10)
theorem t153130_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,6,9,5,7] [] [] t153130 = true := by
  decide +kernel
def t153129 : CertTree := (.conflictDup 2 5 7 10)
theorem t153129_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,6,9,5,7] [] [] t153129 = true := by
  decide +kernel
def t153128 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153128_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,6,9,5,7] [11] [] t153128 = true := by
  decide +kernel
def t153127 : CertTree := (.conflictDup 4 7 7 10)
theorem t153127_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,6,11,5,7] [] [] t153127 = true := by
  decide +kernel
def t153126 : CertTree := (.conflictDup 0 3 5 7)
theorem t153126_ok : checkTreeNode 11 72 12 [1,3,11,2,8,9,6,0,5,7] [] [] t153126 = true := by
  decide +kernel
def t153125 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153125_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,6,0,5,7] [11] [] t153125 = true := by
  decide +kernel
def t153124 : CertTree := (.branch false t185022 [(2,t185023)])
theorem t153124_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,6,10,5,8] [] [] t153124 = true := by
  dsimp only [t153124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185022_ok,t185023_ok]
  decide +kernel
def t153123 : CertTree := (.conflictDup 2 4 8 10)
theorem t153123_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,6,10,5,8] [] [] t153123 = true := by
  decide +kernel
def t153122 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153122_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,6,10,5,8] [11] [] t153122 = true := by
  decide +kernel
def t153121 : CertTree := (.conflictDup 5 7 7 9)
theorem t153121_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,6,11,5,8] [] [] t153121 = true := by
  decide +kernel
def t153120 : CertTree := (.conflictDup 2 4 8 10)
theorem t153120_ok : checkTreeNode 11 72 12 [1,3,11,2,7,10,6,0,5,8] [] [] t153120 = true := by
  decide +kernel
def t153119 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153119_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,6,0,5,8] [11] [] t153119 = true := by
  decide +kernel
def t153118 : CertTree := (.advance 8 10 t185021)
theorem t153118_ok : checkTreeNode 11 72 12 [1,3,0,2,9,6,10,8,5,7] [] [] t153118 = true := by
  dsimp only [t153118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185021_ok]
  decide +kernel
def t153117 : CertTree := (.conflictDup 4 7 7 10)
theorem t153117_ok : checkTreeNode 11 72 12 [1,3,0,2,8,6,9,11,5,7] [] [] t153117 = true := by
  decide +kernel
def t153116 : CertTree := (.conflictDup 0 3 5 7)
theorem t153116_ok : checkTreeNode 11 72 12 [1,3,11,2,8,6,9,0,5,7] [] [] t153116 = true := by
  decide +kernel
def t153115 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153115_ok : checkTreeNode 11 72 12 [1,3,0,2,8,6,9,0,5,7] [11] [] t153115 = true := by
  decide +kernel
def t153114 : CertTree := (.conflictDup 5 7 7 10)
theorem t153114_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,10,9,5,7] [] [] t153114 = true := by
  decide +kernel
def t153113 : CertTree := (.conflictDup 1 3 7 9)
theorem t153113_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,10,9,5,7] [] [] t153113 = true := by
  decide +kernel
def t153112 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153112_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,10,9,5,7] [11] [] t153112 = true := by
  decide +kernel
def t153111 : CertTree := (.conflictDup 5 7 7 10)
theorem t153111_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,11,9,5,7] [] [] t153111 = true := by
  decide +kernel
def t153110 : CertTree := (.conflictDup 1 3 7 9)
theorem t153110_ok : checkTreeNode 11 72 12 [1,3,11,2,6,10,0,9,5,7] [] [] t153110 = true := by
  decide +kernel
def t153109 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153109_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,0,9,5,7] [11] [] t153109 = true := by
  decide +kernel
def t153108 : CertTree := (.conflictDup 3 6 6 8)
theorem t153108_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,9,10,5,7] [] [] t153108 = true := by
  decide +kernel
def t153107 : CertTree := (.conflictDup 1 5 7 10)
theorem t153107_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,9,10,5,7] [] [] t153107 = true := by
  decide +kernel
def t153106 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153106_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,9,10,5,7] [11] [] t153106 = true := by
  decide +kernel
def t153105 : CertTree := (.conflictDup 4 6 7 9)
theorem t153105_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,9,11,5,7] [] [] t153105 = true := by
  decide +kernel
def t153104 : CertTree := (.conflictDup 2 5 5 7)
theorem t153104_ok : checkTreeNode 11 72 12 [1,3,11,2,6,10,9,0,5,7] [] [] t153104 = true := by
  decide +kernel
def t153103 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153103_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,9,0,5,7] [11] [] t153103 = true := by
  decide +kernel
def t153102 : CertTree := (.advance 8 10 t185020)
theorem t153102_ok : checkTreeNode 11 72 12 [1,3,0,2,6,9,10,11,5,7] [] [] t153102 = true := by
  dsimp only [t153102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185020_ok]
  decide +kernel
def t153101 : CertTree := (.conflictDup 2 5 5 7)
theorem t153101_ok : checkTreeNode 11 72 12 [1,3,11,2,6,9,10,0,5,7] [] [] t153101 = true := by
  decide +kernel
def t153100 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153100_ok : checkTreeNode 11 72 12 [1,3,0,2,6,9,10,0,5,7] [11] [] t153100 = true := by
  decide +kernel
def t153099 : CertTree := (.conflictDup 5 7 7 10)
theorem t153099_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,10,7,5,9] [] [] t153099 = true := by
  decide +kernel
def t153098 : CertTree := (.conflictDup 1 3 8 10)
theorem t153098_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,10,7,5,9] [] [] t153098 = true := by
  decide +kernel
def t153097 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153097_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,10,7,5,9] [11] [] t153097 = true := by
  decide +kernel
def t153096 : CertTree := (.conflictDup 5 7 7 10)
theorem t153096_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,11,7,5,9] [] [] t153096 = true := by
  decide +kernel
def t153095 : CertTree := (.conflictDup 1 3 8 10)
theorem t153095_ok : checkTreeNode 11 72 12 [1,3,11,2,6,10,0,7,5,9] [] [] t153095 = true := by
  decide +kernel
def t153094 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153094_ok : checkTreeNode 11 72 12 [1,3,0,2,6,10,0,7,5,9] [11] [] t153094 = true := by
  decide +kernel
def t115180 : CertTree := (.conflictDup 3 5 8 10)
theorem t115180_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,8,6,5,7] [] [] t115180 = true := by
  decide +kernel
def t115179 : CertTree := (.conflictDup 2 4 8 10)
theorem t115179_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,8,6,5,7] [] [] t115179 = true := by
  decide +kernel
def t115178 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115178_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,8,6,5,7] [10] [] t115178 = true := by
  decide +kernel
def t115177 : CertTree := (.conflictDup 3 5 8 10)
theorem t115177_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,9,6,5,7] [] [] t115177 = true := by
  decide +kernel
def t115176 : CertTree := (.conflictDup 2 4 8 10)
theorem t115176_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,9,6,5,7] [] [] t115176 = true := by
  decide +kernel
def t115175 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115175_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,9,6,5,7] [10] [] t115175 = true := by
  decide +kernel
def t115174 : CertTree := (.advance 7 9 t153135)
theorem t115174_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,9,6,5,7] [] [] t115174 = true := by
  dsimp only [t115174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153135_ok]
  decide +kernel
def t115173 : CertTree := (.advance 7 9 t153134)
theorem t115173_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,0,6,5,7] [] [] t115173 = true := by
  dsimp only [t115173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153134_ok]
  decide +kernel
def t115172 : CertTree := (.conflictDup 3 6 7 10)
theorem t115172_ok : checkTreeNode 11 72 11 [1,3,0,2,10,7,9,6,5,8] [] [] t115172 = true := by
  decide +kernel
def t115171 : CertTree := (.conflictDup 1 3 8 10)
theorem t115171_ok : checkTreeNode 11 72 11 [1,3,10,2,0,7,9,6,5,8] [] [] t115171 = true := by
  decide +kernel
def t115170 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115170_ok : checkTreeNode 11 72 11 [1,3,0,2,0,7,9,6,5,8] [10] [] t115170 = true := by
  decide +kernel
def t115169 : CertTree := (.advance 7 9 t153133)
theorem t115169_ok : checkTreeNode 11 72 11 [1,3,0,2,8,7,0,6,5,9] [] [] t115169 = true := by
  dsimp only [t115169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153133_ok]
  decide +kernel
def t115168 : CertTree := (.advance 7 9 t153132)
theorem t115168_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,10,6,5,8] [] [] t115168 = true := by
  dsimp only [t115168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153132_ok]
  decide +kernel
def t115167 : CertTree := (.conflictDup 3 6 7 10)
theorem t115167_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,0,6,5,8] [] [] t115167 = true := by
  decide +kernel
def t115166 : CertTree := (.conflictDup 1 3 8 10)
theorem t115166_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,0,6,5,8] [] [] t115166 = true := by
  decide +kernel
def t115165 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115165_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,0,6,5,8] [10] [] t115165 = true := by
  decide +kernel
def t115164 : CertTree := (.conflictDup 3 5 8 10)
theorem t115164_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,6,8,5,7] [] [] t115164 = true := by
  decide +kernel
def t115163 : CertTree := (.conflictDup 2 4 8 10)
theorem t115163_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,6,8,5,7] [] [] t115163 = true := by
  decide +kernel
def t115162 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115162_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,6,8,5,7] [10] [] t115162 = true := by
  decide +kernel
def t115161 : CertTree := (.conflictDup 4 6 6 9)
theorem t115161_ok : checkTreeNode 11 72 11 [1,3,0,2,9,10,6,8,5,7] [] [] t115161 = true := by
  decide +kernel
def t115160 : CertTree := (.conflictDup 2 4 8 10)
theorem t115160_ok : checkTreeNode 11 72 11 [1,3,10,2,9,0,6,8,5,7] [] [] t115160 = true := by
  decide +kernel
def t115159 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t115159_ok : checkTreeNode 11 72 11 [1,3,0,2,9,0,6,8,5,7] [10] [] t115159 = true := by
  decide +kernel
def t115158 : CertTree := (.advance 3 5 t153131)
theorem t115158_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,6,10,5,7] [] [] t115158 = true := by
  dsimp only [t115158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153131_ok]
  decide +kernel
def t115157 : CertTree := (.conflictDup 2 4 8 10)
theorem t115157_ok : checkTreeNode 11 72 11 [1,3,10,2,9,8,6,0,5,7] [] [] t115157 = true := by
  decide +kernel
def t115156 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t115156_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,6,0,5,7] [10] [] t115156 = true := by
  decide +kernel
def t115155 : CertTree := (.branch false t153128 [(2,t153129),(5,t153130)])
theorem t115155_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,6,9,5,7] [] [] t115155 = true := by
  dsimp only [t115155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153128_ok,t153129_ok,t153130_ok]
  decide +kernel
def t115154 : CertTree := (.branch false t153125 [(2,t153126),(7,t153127)])
theorem t115154_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,6,0,5,7] [] [] t115154 = true := by
  dsimp only [t115154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153125_ok,t153126_ok,t153127_ok]
  decide +kernel
def t115153 : CertTree := (.branch false t153122 [(2,t153123),(5,t153124)])
theorem t115153_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,6,10,5,8] [] [] t115153 = true := by
  dsimp only [t115153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153122_ok,t153123_ok,t153124_ok]
  decide +kernel
def t115152 : CertTree := (.branch false t153119 [(2,t153120),(7,t153121)])
theorem t115152_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,6,0,5,8] [] [] t115152 = true := by
  dsimp only [t115152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153119_ok,t153120_ok,t153121_ok]
  decide +kernel
def t115151 : CertTree := (.conflictDup 1 3 8 10)
theorem t115151_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,6,0,5,8] [] [] t115151 = true := by
  decide +kernel
def t115150 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t115150_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,6,0,5,8] [10] [] t115150 = true := by
  decide +kernel
def t115149 : CertTree := (.conflictDup 3 5 8 10)
theorem t115149_ok : checkTreeNode 11 72 11 [1,3,0,2,10,6,9,8,5,7] [] [] t115149 = true := by
  decide +kernel
def t115148 : CertTree := (.conflictDup 2 4 8 10)
theorem t115148_ok : checkTreeNode 11 72 11 [1,3,10,2,0,6,9,8,5,7] [] [] t115148 = true := by
  decide +kernel
def t115147 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115147_ok : checkTreeNode 11 72 11 [1,3,0,2,0,6,9,8,5,7] [10] [] t115147 = true := by
  decide +kernel
def t115146 : CertTree := (.advance 3 5 t153118)
theorem t115146_ok : checkTreeNode 11 72 11 [1,3,0,2,9,6,10,8,5,7] [] [] t115146 = true := by
  dsimp only [t115146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153118_ok]
  decide +kernel
def t115145 : CertTree := (.conflictDup 2 4 8 10)
theorem t115145_ok : checkTreeNode 11 72 11 [1,3,10,2,9,6,0,8,5,7] [] [] t115145 = true := by
  decide +kernel
def t115144 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115144_ok : checkTreeNode 11 72 11 [1,3,0,2,9,6,0,8,5,7] [10] [] t115144 = true := by
  decide +kernel
def t115143 : CertTree := (.conflictDup 4 6 7 9)
theorem t115143_ok : checkTreeNode 11 72 11 [1,3,0,2,9,6,8,10,5,7] [] [] t115143 = true := by
  decide +kernel
def t115142 : CertTree := (.conflictDup 2 4 8 10)
theorem t115142_ok : checkTreeNode 11 72 11 [1,3,10,2,9,6,8,0,5,7] [] [] t115142 = true := by
  decide +kernel
def t115141 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t115141_ok : checkTreeNode 11 72 11 [1,3,0,2,9,6,8,0,5,7] [10] [] t115141 = true := by
  decide +kernel
def t115140 : CertTree := (.branch false t153115 [(2,t153116),(7,t153117)])
theorem t115140_ok : checkTreeNode 11 72 11 [1,3,0,2,8,6,9,0,5,7] [] [] t115140 = true := by
  dsimp only [t115140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153115_ok,t153116_ok,t153117_ok]
  decide +kernel
def t115139 : CertTree := (.conflictDup 3 5 7 9)
theorem t115139_ok : checkTreeNode 11 72 11 [1,3,0,2,10,6,9,7,5,8] [] [] t115139 = true := by
  decide +kernel
def t115138 : CertTree := (.conflictDup 1 3 8 10)
theorem t115138_ok : checkTreeNode 11 72 11 [1,3,10,2,0,6,9,7,5,8] [] [] t115138 = true := by
  decide +kernel
def t115137 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115137_ok : checkTreeNode 11 72 11 [1,3,0,2,0,6,9,7,5,8] [10] [] t115137 = true := by
  decide +kernel
def t115136 : CertTree := (.conflictDup 3 6 6 8)
theorem t115136_ok : checkTreeNode 11 72 11 [1,3,0,2,9,6,10,7,5,8] [] [] t115136 = true := by
  decide +kernel
def t115135 : CertTree := (.conflictDup 1 3 8 10)
theorem t115135_ok : checkTreeNode 11 72 11 [1,3,10,2,9,6,0,7,5,8] [] [] t115135 = true := by
  decide +kernel
def t115134 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115134_ok : checkTreeNode 11 72 11 [1,3,0,2,9,6,0,7,5,8] [10] [] t115134 = true := by
  decide +kernel
def t115133 : CertTree := (.branch false t153112 [(2,t153113),(5,t153114)])
theorem t115133_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,10,9,5,7] [] [] t115133 = true := by
  dsimp only [t115133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153112_ok,t153113_ok,t153114_ok]
  decide +kernel
def t115132 : CertTree := (.branch false t153109 [(2,t153110),(6,t153111)])
theorem t115132_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,0,9,5,7] [] [] t115132 = true := by
  dsimp only [t115132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153109_ok,t153110_ok,t153111_ok]
  decide +kernel
def t115131 : CertTree := (.conflictDup 2 4 8 10)
theorem t115131_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,0,9,5,7] [] [] t115131 = true := by
  decide +kernel
def t115130 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115130_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,0,9,5,7] [10] [] t115130 = true := by
  decide +kernel
def t115129 : CertTree := (.branch false t153106 [(2,t153107),(5,t153108)])
theorem t115129_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,9,10,5,7] [] [] t115129 = true := by
  dsimp only [t115129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153106_ok,t153107_ok,t153108_ok]
  decide +kernel
def t115128 : CertTree := (.branch false t153103 [(2,t153104),(7,t153105)])
theorem t115128_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,9,0,5,7] [] [] t115128 = true := by
  dsimp only [t115128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153103_ok,t153104_ok,t153105_ok]
  decide +kernel
def t115127 : CertTree := (.conflictDup 2 4 8 10)
theorem t115127_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,9,0,5,7] [] [] t115127 = true := by
  decide +kernel
def t115126 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t115126_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,9,0,5,7] [10] [] t115126 = true := by
  decide +kernel
def t115125 : CertTree := (.conflictDup 4 6 7 9)
theorem t115125_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,0,10,5,7] [] [] t115125 = true := by
  decide +kernel
def t115124 : CertTree := (.branch false t153100 [(2,t153101),(7,t153102)])
theorem t115124_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,10,0,5,7] [] [] t115124 = true := by
  dsimp only [t115124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153100_ok,t153101_ok,t153102_ok]
  decide +kernel
def t115123 : CertTree := (.conflictDup 2 4 8 10)
theorem t115123_ok : checkTreeNode 11 72 11 [1,3,10,2,6,9,0,0,5,7] [] [] t115123 = true := by
  decide +kernel
def t115122 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115122_ok : checkTreeNode 11 72 11 [1,3,0,2,6,9,0,0,5,7] [10] [] t115122 = true := by
  decide +kernel
def t115121 : CertTree := (.branch false t153097 [(2,t153098),(5,t153099)])
theorem t115121_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,10,7,5,9] [] [] t115121 = true := by
  dsimp only [t115121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153097_ok,t153098_ok,t153099_ok]
  decide +kernel
def t115120 : CertTree := (.branch false t153094 [(2,t153095),(6,t153096)])
theorem t115120_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,0,7,5,9] [] [] t115120 = true := by
  dsimp only [t115120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153094_ok,t153095_ok,t153096_ok]
  decide +kernel
def t115119 : CertTree := (.conflictDup 0 3 8 10)
theorem t115119_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,0,7,5,9] [] [] t115119 = true := by
  decide +kernel
def t115118 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115118_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,0,7,5,9] [10] [] t115118 = true := by
  decide +kernel
def t76602 : CertTree := (.branch false t115178 [(2,t115179),(4,t115180)])
theorem t76602_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,8,6,5,7] [] [] t76602 = true := by
  dsimp only [t76602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115178_ok,t115179_ok,t115180_ok]
  decide +kernel
def t76601 : CertTree := (.conflictDup 3 5 7 9)
theorem t76601_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,8,6,5,7] [] [] t76601 = true := by
  decide +kernel
def t76600 : CertTree := (.conflictDup 1 3 8 10)
theorem t76600_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,8,6,5,7] [] [] t76600 = true := by
  decide +kernel
def t76599 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76599_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,8,6,5,7] [9] [] t76599 = true := by
  decide +kernel
def t76598 : CertTree := (.branch false t115175 [(2,t115176),(4,t115177)])
theorem t76598_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,9,6,5,7] [] [] t76598 = true := by
  dsimp only [t76598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115175_ok,t115176_ok,t115177_ok]
  decide +kernel
def t76597 : CertTree := (.conflictDup 3 5 7 9)
theorem t76597_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,0,6,5,7] [] [] t76597 = true := by
  decide +kernel
def t76596 : CertTree := (.conflictDup 1 3 8 10)
theorem t76596_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,0,6,5,7] [] [] t76596 = true := by
  decide +kernel
def t76595 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76595_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,0,6,5,7] [9] [] t76595 = true := by
  decide +kernel
def t76594 : CertTree := (.advance 3 5 t115174)
theorem t76594_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,9,6,5,7] [] [] t76594 = true := by
  dsimp only [t76594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115174_ok]
  decide +kernel
def t76593 : CertTree := (.advance 3 5 t115173)
theorem t76593_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,0,6,5,7] [] [] t76593 = true := by
  dsimp only [t76593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115173_ok]
  decide +kernel
def t76592 : CertTree := (.conflictDup 1 3 8 10)
theorem t76592_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,0,6,5,7] [] [] t76592 = true := by
  decide +kernel
def t76591 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t76591_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,0,6,5,7] [9] [] t76591 = true := by
  decide +kernel
def t76590 : CertTree := (.branch false t115170 [(2,t115171),(4,t115172)])
theorem t76590_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,9,6,5,8] [] [] t76590 = true := by
  dsimp only [t76590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115170_ok,t115171_ok,t115172_ok]
  decide +kernel
def t76589 : CertTree := (.conflictDup 3 5 7 9)
theorem t76589_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,0,6,5,8] [] [] t76589 = true := by
  decide +kernel
def t76588 : CertTree := (.conflictDup 0 3 8 10)
theorem t76588_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,0,6,5,8] [] [] t76588 = true := by
  decide +kernel
def t76587 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76587_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,0,6,5,8] [9] [] t76587 = true := by
  decide +kernel
def t76586 : CertTree := (.advance 3 5 t115169)
theorem t76586_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,6,5,9] [] [] t76586 = true := by
  dsimp only [t76586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115169_ok]
  decide +kernel
def t76585 : CertTree := (.conflictDup 4 6 6 8)
theorem t76585_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,9,6,5,0] [] [] t76585 = true := by
  decide +kernel
def t76584 : CertTree := (.conflictDup 2 4 7 9)
theorem t76584_ok : checkTreeNode 11 72 10 [1,3,9,2,8,7,0,6,5,0] [] [] t76584 = true := by
  decide +kernel
def t76583 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t76583_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,6,5,0] [9] [] t76583 = true := by
  decide +kernel
def t76582 : CertTree := (.branch false t115165 [(2,t115166),(5,t115167),(6,t115168)])
theorem t76582_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,0,6,5,8] [] [] t76582 = true := by
  dsimp only [t76582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115165_ok,t115166_ok,t115167_ok,t115168_ok]
  decide +kernel
def t76581 : CertTree := (.branch false t115162 [(2,t115163),(4,t115164)])
theorem t76581_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,6,8,5,7] [] [] t76581 = true := by
  dsimp only [t76581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115162_ok,t115163_ok,t115164_ok]
  decide +kernel
def t76580 : CertTree := (.branch false t115159 [(2,t115160),(5,t115161)])
theorem t76580_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,6,8,5,7] [] [] t76580 = true := by
  dsimp only [t76580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115159_ok,t115160_ok,t115161_ok]
  decide +kernel
def t76579 : CertTree := (.conflictDup 1 3 8 10)
theorem t76579_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,6,8,5,7] [] [] t76579 = true := by
  decide +kernel
def t76578 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76578_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,6,8,5,7] [9] [] t76578 = true := by
  decide +kernel
def t76577 : CertTree := (.conflictDup 5 7 7 9)
theorem t76577_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,6,9,5,7] [] [] t76577 = true := by
  decide +kernel
def t76576 : CertTree := (.branch false t115156 [(2,t115157),(7,t115158)])
theorem t76576_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,6,0,5,7] [] [] t76576 = true := by
  dsimp only [t76576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115156_ok,t115157_ok,t115158_ok]
  decide +kernel
def t76575 : CertTree := (.conflictDup 1 3 8 10)
theorem t76575_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,6,0,5,7] [] [] t76575 = true := by
  decide +kernel
def t76574 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76574_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,6,0,5,7] [9] [] t76574 = true := by
  decide +kernel
def t76573 : CertTree := (.advance 3 5 t115155)
theorem t76573_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,6,9,5,7] [] [] t76573 = true := by
  dsimp only [t76573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115155_ok]
  decide +kernel
def t76572 : CertTree := (.advance 3 5 t115154)
theorem t76572_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,6,0,5,7] [] [] t76572 = true := by
  dsimp only [t76572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115154_ok]
  decide +kernel
def t76571 : CertTree := (.conflictDup 1 3 8 10)
theorem t76571_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,6,0,5,7] [] [] t76571 = true := by
  decide +kernel
def t76570 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t76570_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,6,0,5,7] [9] [] t76570 = true := by
  decide +kernel
def t76569 : CertTree := (.branch false t115150 [(2,t115151),(5,t115152),(7,t115153)])
theorem t76569_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,6,0,5,8] [] [] t76569 = true := by
  dsimp only [t76569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115150_ok,t115151_ok,t115152_ok,t115153_ok]
  decide +kernel
def t76568 : CertTree := (.branch false t115147 [(2,t115148),(4,t115149)])
theorem t76568_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,9,8,5,7] [] [] t76568 = true := by
  dsimp only [t76568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115147_ok,t115148_ok,t115149_ok]
  decide +kernel
def t76567 : CertTree := (.branch false t115144 [(2,t115145),(6,t115146)])
theorem t76567_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,0,8,5,7] [] [] t76567 = true := by
  dsimp only [t76567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115144_ok,t115145_ok,t115146_ok]
  decide +kernel
def t76566 : CertTree := (.conflictDup 1 3 8 10)
theorem t76566_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,0,8,5,7] [] [] t76566 = true := by
  decide +kernel
def t76565 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76565_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,0,8,5,7] [9] [] t76565 = true := by
  decide +kernel
def t76564 : CertTree := (.conflictDup 5 7 7 9)
theorem t76564_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,8,9,5,7] [] [] t76564 = true := by
  decide +kernel
def t76563 : CertTree := (.branch false t115141 [(2,t115142),(7,t115143)])
theorem t76563_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,8,0,5,7] [] [] t76563 = true := by
  dsimp only [t76563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115141_ok,t115142_ok,t115143_ok]
  decide +kernel
def t76562 : CertTree := (.conflictDup 1 3 8 10)
theorem t76562_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,8,0,5,7] [] [] t76562 = true := by
  decide +kernel
def t76561 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76561_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,8,0,5,7] [9] [] t76561 = true := by
  decide +kernel
def t76560 : CertTree := (.conflictDup 4 6 7 9)
theorem t76560_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,9,5,7] [] [] t76560 = true := by
  decide +kernel
def t76559 : CertTree := (.advance 3 5 t115140)
theorem t76559_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,9,0,5,7] [] [] t76559 = true := by
  dsimp only [t76559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115140_ok]
  decide +kernel
def t76558 : CertTree := (.conflictDup 1 3 8 10)
theorem t76558_ok : checkTreeNode 11 72 10 [1,3,9,2,8,6,0,0,5,7] [] [] t76558 = true := by
  decide +kernel
def t76557 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t76557_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,0,5,7] [9] [] t76557 = true := by
  decide +kernel
def t76556 : CertTree := (.branch false t115137 [(2,t115138),(4,t115139)])
theorem t76556_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,9,7,5,8] [] [] t76556 = true := by
  dsimp only [t76556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115137_ok,t115138_ok,t115139_ok]
  decide +kernel
def t76555 : CertTree := (.branch false t115134 [(2,t115135),(6,t115136)])
theorem t76555_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,0,7,5,8] [] [] t76555 = true := by
  dsimp only [t76555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115134_ok,t115135_ok,t115136_ok]
  decide +kernel
def t76554 : CertTree := (.conflictDup 0 3 8 10)
theorem t76554_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,0,7,5,8] [] [] t76554 = true := by
  decide +kernel
def t76553 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76553_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,0,7,5,8] [9] [] t76553 = true := by
  decide +kernel
def t76552 : CertTree := (.conflictDup 4 6 8 10)
theorem t76552_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,7,5,9] [] [] t76552 = true := by
  decide +kernel
def t76551 : CertTree := (.conflictDup 3 6 6 8)
theorem t76551_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,9,7,5,0] [] [] t76551 = true := by
  decide +kernel
def t76550 : CertTree := (.conflictDup 1 3 7 9)
theorem t76550_ok : checkTreeNode 11 72 10 [1,3,9,2,8,6,0,7,5,0] [] [] t76550 = true := by
  decide +kernel
def t76549 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t76549_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,7,5,0] [9] [] t76549 = true := by
  decide +kernel
def t76548 : CertTree := (.branch false t115130 [(2,t115131),(5,t115132),(6,t115133)])
theorem t76548_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,9,5,7] [] [] t76548 = true := by
  dsimp only [t76548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115130_ok,t115131_ok,t115132_ok,t115133_ok]
  decide +kernel
def t76547 : CertTree := (.branch false t115126 [(2,t115127),(5,t115128),(7,t115129)])
theorem t76547_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,9,0,5,7] [] [] t76547 = true := by
  dsimp only [t76547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115126_ok,t115127_ok,t115128_ok,t115129_ok]
  decide +kernel
def t76546 : CertTree := (.branch false t115122 [(2,t115123),(6,t115124),(7,t115125)])
theorem t76546_ok : checkTreeNode 11 72 10 [1,3,0,2,6,9,0,0,5,7] [] [] t76546 = true := by
  dsimp only [t76546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115122_ok,t115123_ok,t115124_ok,t115125_ok]
  decide +kernel
def t76545 : CertTree := (.conflictDup 1 3 8 10)
theorem t76545_ok : checkTreeNode 11 72 10 [1,3,9,2,6,0,0,0,5,7] [] [] t76545 = true := by
  decide +kernel
def t76544 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t76544_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,0,5,7] [9] [] t76544 = true := by
  decide +kernel
def t76543 : CertTree := (.branch false t115118 [(2,t115119),(5,t115120),(6,t115121)])
theorem t76543_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,7,5,9] [] [] t76543 = true := by
  dsimp only [t76543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115118_ok,t115119_ok,t115120_ok,t115121_ok]
  decide +kernel
def t76542 : CertTree := (.dual 10002 [(645,p 0xa94a48a520528e4c9314418834618828c2),(323,p 0x54a52452903c731431882c518828c2),(645,p 0x5294)] [])
theorem t76542_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,9,7,5,0] [] [] t76542 = true := by
  decide +kernel
def t76541 : CertTree := (.dual 10002 [(645,p 0xa94a48a520a92730939441c834618828c2),(323,p 0x54a52452904c739839ca2c518828c2),(645,p 0xa52839ce)] [])
theorem t76541_ok : checkTreeNode 11 72 10 [1,3,0,2,6,9,0,7,5,0] [] [] t76541 = true := by
  decide +kernel
def t76540 : CertTree := (.conflictDup 1 3 7 9)
theorem t76540_ok : checkTreeNode 11 72 10 [1,3,9,2,6,0,0,7,5,0] [] [] t76540 = true := by
  decide +kernel
def t76539 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t76539_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,7,5,0] [9] [] t76539 = true := by
  decide +kernel
def t43587 : CertTree := (.branch false t76599 [(2,t76600),(4,t76601),(5,t76602)])
theorem t43587_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,8,6,5,7] [] [] t43587 = true := by
  dsimp only [t43587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76599_ok,t76600_ok,t76601_ok,t76602_ok]
  decide +kernel
def t43586 : CertTree := (.branch false t76595 [(2,t76596),(4,t76597),(6,t76598)])
theorem t43586_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,0,6,5,7] [] [] t43586 = true := by
  dsimp only [t43586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76595_ok,t76596_ok,t76597_ok,t76598_ok]
  decide +kernel
def t43585 : CertTree := (.branch false t76591 [(2,t76592),(5,t76593),(6,t76594)])
theorem t43585_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,0,6,5,7] [] [] t43585 = true := by
  dsimp only [t43585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76591_ok,t76592_ok,t76593_ok,t76594_ok]
  decide +kernel
def t43584 : CertTree := (.conflictDup 0 3 8 10)
theorem t43584_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,0,6,5,7] [] [] t43584 = true := by
  decide +kernel
def t43583 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43583_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,0,6,5,7] [8] [] t43583 = true := by
  decide +kernel
def t43582 : CertTree := (.conflictDup 6 8 8 10)
theorem t43582_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,6,5,8] [] [] t43582 = true := by
  decide +kernel
def t43581 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43581_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,7,6,5,0] [] [] t43581 = true := by
  decide +kernel
def t43580 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43580_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,7,6,5,0] [] [] t43580 = true := by
  decide +kernel
def t43579 : CertTree := (.conflictDup 1 3 7 9)
theorem t43579_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,7,6,5,0] [] [] t43579 = true := by
  decide +kernel
def t43578 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t43578_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,6,5,0] [8] [] t43578 = true := by
  decide +kernel
def t43577 : CertTree := (.branch false t76587 [(2,t76588),(4,t76589),(6,t76590)])
theorem t43577_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,6,5,8] [] [] t43577 = true := by
  dsimp only [t43577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76587_ok,t76588_ok,t76589_ok,t76590_ok]
  decide +kernel
def t43576 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43576_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,8,6,5,0] [] [] t43576 = true := by
  decide +kernel
def t43575 : CertTree := (.branch false t76583 [(2,t76584),(6,t76585),(9,t76586)])
theorem t43575_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,0,6,5,0] [] [] t43575 = true := by
  dsimp only [t43575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76583_ok,t76584_ok,t76585_ok,t76586_ok]
  decide +kernel
def t43574 : CertTree := (.conflictDup 1 3 7 9)
theorem t43574_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,0,6,5,0] [] [] t43574 = true := by
  decide +kernel
def t43573 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43573_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,6,5,0] [8] [] t43573 = true := by
  decide +kernel
def t43572 : CertTree := (.advance 3 5 t76582)
theorem t43572_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,6,5,8] [] [] t43572 = true := by
  dsimp only [t43572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76582_ok]
  decide +kernel
def t43571 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43571_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,8,6,5,0] [] [] t43571 = true := by
  decide +kernel
def t43570 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730839441c834618830c2),(6667,p 0x5294)] [])
theorem t43570_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,0,6,5,0] [] [] t43570 = true := by
  decide +kernel
def t43569 : CertTree := (.conflictDup 1 3 7 9)
theorem t43569_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,0,6,5,0] [] [] t43569 = true := by
  decide +kernel
def t43568 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t43568_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,6,5,0] [8] [] t43568 = true := by
  decide +kernel
def t43567 : CertTree := (.branch false t76578 [(2,t76579),(4,t76580),(5,t76581)])
theorem t43567_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,8,5,7] [] [] t43567 = true := by
  dsimp only [t43567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76578_ok,t76579_ok,t76580_ok,t76581_ok]
  decide +kernel
def t43566 : CertTree := (.branch false t76574 [(2,t76575),(4,t76576),(7,t76577)])
theorem t43566_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,6,0,5,7] [] [] t43566 = true := by
  dsimp only [t43566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76574_ok,t76575_ok,t76576_ok,t76577_ok]
  decide +kernel
def t43565 : CertTree := (.branch false t76570 [(2,t76571),(5,t76572),(7,t76573)])
theorem t43565_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,6,0,5,7] [] [] t43565 = true := by
  dsimp only [t43565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76570_ok,t76571_ok,t76572_ok,t76573_ok]
  decide +kernel
def t43564 : CertTree := (.conflictDup 0 3 8 10)
theorem t43564_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,6,0,5,7] [] [] t43564 = true := by
  decide +kernel
def t43563 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43563_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,0,5,7] [8] [] t43563 = true := by
  decide +kernel
def t43562 : CertTree := (.conflictDup 6 8 8 10)
theorem t43562_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,7,5,8] [] [] t43562 = true := by
  decide +kernel
def t43561 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43561_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,6,7,5,0] [] [] t43561 = true := by
  decide +kernel
def t43560 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43560_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,6,7,5,0] [] [] t43560 = true := by
  decide +kernel
def t43559 : CertTree := (.conflictDup 0 3 7 9)
theorem t43559_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,6,7,5,0] [] [] t43559 = true := by
  decide +kernel
def t43558 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t43558_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,7,5,0] [8] [] t43558 = true := by
  decide +kernel
def t43557 : CertTree := (.conflictDup 5 7 8 10)
theorem t43557_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,6,0,5,8] [] [] t43557 = true := by
  decide +kernel
def t43556 : CertTree := (.conflictDup 5 7 7 9)
theorem t43556_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,6,8,5,0] [] [] t43556 = true := by
  decide +kernel
def t43555 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t43555_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,6,0,5,0] [] [] t43555 = true := by
  decide +kernel
def t43554 : CertTree := (.conflictDup 1 4 5 7)
theorem t43554_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,6,0,5,0] [] [] t43554 = true := by
  decide +kernel
def t43553 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43553_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,6,0,5,0] [8] [] t43553 = true := by
  decide +kernel
def t43552 : CertTree := (.advance 3 5 t76569)
theorem t43552_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,6,0,5,8] [] [] t43552 = true := by
  dsimp only [t43552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76569_ok]
  decide +kernel
def t43551 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43551_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,6,8,5,0] [] [] t43551 = true := by
  decide +kernel
def t43550 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t43550_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,6,0,5,0] [] [] t43550 = true := by
  decide +kernel
def t43549 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t43549_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,6,0,5,0] [] [] t43549 = true := by
  decide +kernel
def t43548 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t43548_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,6,0,5,0] [8] [] t43548 = true := by
  decide +kernel
def t43547 : CertTree := (.branch false t76565 [(2,t76566),(4,t76567),(6,t76568)])
theorem t43547_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,8,5,7] [] [] t43547 = true := by
  dsimp only [t43547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76565_ok,t76566_ok,t76567_ok,t76568_ok]
  decide +kernel
def t43546 : CertTree := (.branch false t76561 [(2,t76562),(4,t76563),(7,t76564)])
theorem t43546_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,8,0,5,7] [] [] t43546 = true := by
  dsimp only [t43546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76561_ok,t76562_ok,t76563_ok,t76564_ok]
  decide +kernel
def t43545 : CertTree := (.branch false t76557 [(2,t76558),(6,t76559),(7,t76560)])
theorem t43545_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,0,0,5,7] [] [] t43545 = true := by
  dsimp only [t43545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76557_ok,t76558_ok,t76559_ok,t76560_ok]
  decide +kernel
def t43544 : CertTree := (.conflictDup 0 3 8 10)
theorem t43544_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,0,0,5,7] [] [] t43544 = true := by
  decide +kernel
def t43543 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43543_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,0,5,7] [8] [] t43543 = true := by
  decide +kernel
def t43542 : CertTree := (.branch false t76553 [(2,t76554),(4,t76555),(6,t76556)])
theorem t43542_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,7,5,8] [] [] t43542 = true := by
  dsimp only [t43542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76553_ok,t76554_ok,t76555_ok,t76556_ok]
  decide +kernel
def t43541 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43541_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,8,7,5,0] [] [] t43541 = true := by
  decide +kernel
def t43540 : CertTree := (.branch false t76549 [(2,t76550),(6,t76551),(9,t76552)])
theorem t43540_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,0,7,5,0] [] [] t43540 = true := by
  dsimp only [t43540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76549_ok,t76550_ok,t76551_ok,t76552_ok]
  decide +kernel
def t43539 : CertTree := (.conflictDup 0 3 7 9)
theorem t43539_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,0,7,5,0] [] [] t43539 = true := by
  decide +kernel
def t43538 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43538_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,7,5,0] [8] [] t43538 = true := by
  decide +kernel
def t43537 : CertTree := (.conflictDup 5 7 8 10)
theorem t43537_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,7,0,5,8] [] [] t43537 = true := by
  decide +kernel
def t43536 : CertTree := (.conflictDup 5 7 7 9)
theorem t43536_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,7,8,5,0] [] [] t43536 = true := by
  decide +kernel
def t43535 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t43535_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,7,0,5,0] [] [] t43535 = true := by
  decide +kernel
def t43534 : CertTree := (.conflictDup 1 4 5 7)
theorem t43534_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,7,0,5,0] [] [] t43534 = true := by
  decide +kernel
def t43533 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43533_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,7,0,5,0] [8] [] t43533 = true := by
  decide +kernel
def t43532 : CertTree := (.conflictDup 4 6 8 10)
theorem t43532_ok : checkTreeNode 11 72 9 [1,3,0,2,7,6,0,0,5,8] [] [] t43532 = true := by
  decide +kernel
def t43531 : CertTree := (.conflictDup 4 6 7 9)
theorem t43531_ok : checkTreeNode 11 72 9 [1,3,0,2,7,6,0,8,5,0] [] [] t43531 = true := by
  decide +kernel
def t43530 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t43530_ok : checkTreeNode 11 72 9 [1,3,0,2,7,6,8,0,5,0] [] [] t43530 = true := by
  decide +kernel
def t43529 : CertTree := (.conflictDup 1 4 4 6)
theorem t43529_ok : checkTreeNode 11 72 9 [1,3,8,2,7,6,0,0,5,0] [] [] t43529 = true := by
  decide +kernel
def t43528 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t43528_ok : checkTreeNode 11 72 9 [1,3,0,2,7,6,0,0,5,0] [8] [] t43528 = true := by
  decide +kernel
def t43527 : CertTree := (.branch false t76544 [(2,t76545),(5,t76546),(6,t76547),(7,t76548)])
theorem t43527_ok : checkTreeNode 11 72 9 [1,3,0,2,6,0,0,0,5,7] [] [] t43527 = true := by
  dsimp only [t43527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76544_ok,t76545_ok,t76546_ok,t76547_ok,t76548_ok]
  decide +kernel
def t43526 : CertTree := (.branch false t76539 [(2,t76540),(5,t76541),(6,t76542),(9,t76543)])
theorem t43526_ok : checkTreeNode 11 72 9 [1,3,0,2,6,0,0,7,5,0] [] [] t43526 = true := by
  dsimp only [t43526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76539_ok,t76540_ok,t76541_ok,t76542_ok,t76543_ok]
  decide +kernel
def t21255 : CertTree := (.branch false t43583 [(2,t43584),(4,t43585),(5,t43586),(6,t43587)])
theorem t21255_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,6,5,7] [] [] t21255 = true := by
  dsimp only [t21255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43583_ok,t43584_ok,t43585_ok,t43586_ok,t43587_ok]
  decide +kernel
def t21254 : CertTree := (.branch false t43578 [(2,t43579),(4,t43580),(5,t43581),(9,t43582)])
theorem t21254_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,7,6,5,0] [] [] t21254 = true := by
  dsimp only [t21254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43578_ok,t43579_ok,t43580_ok,t43581_ok,t43582_ok]
  decide +kernel
def t21253 : CertTree := (.branch false t43573 [(2,t43574),(4,t43575),(6,t43576),(9,t43577)])
theorem t21253_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,0,6,5,0] [] [] t21253 = true := by
  dsimp only [t21253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43573_ok,t43574_ok,t43575_ok,t43576_ok,t43577_ok]
  decide +kernel
def t21252 : CertTree := (.branch false t43568 [(2,t43569),(5,t43570),(6,t43571),(9,t43572)])
theorem t21252_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,0,6,5,0] [] [] t21252 = true := by
  dsimp only [t21252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43568_ok,t43569_ok,t43570_ok,t43571_ok,t43572_ok]
  decide +kernel
def t21251 : CertTree := (.conflictDup 0 3 7 9)
theorem t21251_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,0,6,5,0] [] [] t21251 = true := by
  decide +kernel
def t21250 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t21250_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,6,5,0] [7] [] t21250 = true := by
  decide +kernel
def t21249 : CertTree := (.branch false t43563 [(2,t43564),(4,t43565),(5,t43566),(7,t43567)])
theorem t21249_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,0,5,7] [] [] t21249 = true := by
  dsimp only [t21249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43563_ok,t43564_ok,t43565_ok,t43566_ok,t43567_ok]
  decide +kernel
def t21248 : CertTree := (.branch false t43558 [(2,t43559),(4,t43560),(5,t43561),(9,t43562)])
theorem t21248_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,7,5,0] [] [] t21248 = true := by
  dsimp only [t21248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43558_ok,t43559_ok,t43560_ok,t43561_ok,t43562_ok]
  decide +kernel
def t21247 : CertTree := (.branch false t43553 [(2,t43554),(4,t43555),(7,t43556),(9,t43557)])
theorem t21247_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,6,0,5,0] [] [] t21247 = true := by
  dsimp only [t21247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43553_ok,t43554_ok,t43555_ok,t43556_ok,t43557_ok]
  decide +kernel
def t21246 : CertTree := (.branch false t43548 [(2,t43549),(5,t43550),(7,t43551),(9,t43552)])
theorem t21246_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,6,0,5,0] [] [] t21246 = true := by
  dsimp only [t21246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43548_ok,t43549_ok,t43550_ok,t43551_ok,t43552_ok]
  decide +kernel
def t21245 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t21245_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,6,0,5,0] [] [] t21245 = true := by
  decide +kernel
def t21244 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t21244_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,0,5,0] [7] [] t21244 = true := by
  decide +kernel
def t21243 : CertTree := (.branch false t43543 [(2,t43544),(4,t43545),(6,t43546),(7,t43547)])
theorem t21243_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,0,5,7] [] [] t21243 = true := by
  dsimp only [t21243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43543_ok,t43544_ok,t43545_ok,t43546_ok,t43547_ok]
  decide +kernel
def t21242 : CertTree := (.branch false t43538 [(2,t43539),(4,t43540),(6,t43541),(9,t43542)])
theorem t21242_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,7,5,0] [] [] t21242 = true := by
  dsimp only [t21242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43538_ok,t43539_ok,t43540_ok,t43541_ok,t43542_ok]
  decide +kernel
def t21241 : CertTree := (.branch false t43533 [(2,t43534),(4,t43535),(7,t43536),(9,t43537)])
theorem t21241_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,7,0,5,0] [] [] t21241 = true := by
  dsimp only [t21241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43533_ok,t43534_ok,t43535_ok,t43536_ok,t43537_ok]
  decide +kernel
def t21240 : CertTree := (.branch false t43528 [(2,t43529),(6,t43530),(7,t43531),(9,t43532)])
theorem t21240_ok : checkTreeNode 11 72 8 [1,3,0,2,7,6,0,0,5,0] [] [] t21240 = true := by
  dsimp only [t21240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43528_ok,t43529_ok,t43530_ok,t43531_ok,t43532_ok]
  decide +kernel
def t21239 : CertTree := (.dual 10000 [(1111,p 0xa94a4954c7398398a18a40a51852882942),(2222,p 0x2a52924c739c318a),(2223,p 0xa52839ce)] [])
theorem t21239_ok : checkTreeNode 11 72 8 [1,3,7,2,0,6,0,0,5,0] [] [] t21239 = true := by
  decide +kernel
def t21238 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t21238_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,0,5,0] [7] [] t21238 = true := by
  decide +kernel
def t21237 : CertTree := (.advance 3 5 t43527)
theorem t21237_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,0,5,7] [] [] t21237 = true := by
  dsimp only [t21237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43527_ok]
  decide +kernel
def t21236 : CertTree := (.advance 3 5 t43526)
theorem t21236_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,7,5,0] [] [] t21236 = true := by
  dsimp only [t21236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43526_ok]
  decide +kernel
def t21235 : CertTree := (.dual 10000 [(1111,p 0x1529492a520e44731439882c518828c2),(2222,p 0x14a508420318c),(3334,p 0x5294)] [])
theorem t21235_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,7,0,5,0] [] [] t21235 = true := by
  decide +kernel
def t21234 : CertTree := (.dual 9999 [(833,p 0x1529492aa92730839441c834618830c2),(1667,p 0xa5284210),(5000,p 0x5294)] [])
theorem t21234_ok : checkTreeNode 11 72 8 [1,3,0,2,6,7,0,0,5,0] [] [] t21234 = true := by
  decide +kernel
def t21233 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t21233_ok : checkTreeNode 11 72 8 [1,3,7,2,6,0,0,0,5,0] [] [] t21233 = true := by
  decide +kernel
def t21232 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t21232_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,0,5,0] [7] [] t21232 = true := by
  decide +kernel
def t7869 : CertTree := (.branch false t21250 [(2,t21251),(4,t21252),(5,t21253),(6,t21254),(9,t21255)])
theorem t7869_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,6,5,0] [] [] t7869 = true := by
  dsimp only [t7869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21250_ok,t21251_ok,t21252_ok,t21253_ok,t21254_ok,t21255_ok]
  decide +kernel
def t7868 : CertTree := (.branch false t21244 [(2,t21245),(4,t21246),(5,t21247),(7,t21248),(9,t21249)])
theorem t7868_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,6,0,5,0] [] [] t7868 = true := by
  dsimp only [t7868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21244_ok,t21245_ok,t21246_ok,t21247_ok,t21248_ok,t21249_ok]
  decide +kernel
def t7867 : CertTree := (.branch false t21238 [(2,t21239),(4,t21240),(6,t21241),(7,t21242),(9,t21243)])
theorem t7867_ok : checkTreeNode 11 72 7 [1,3,0,2,0,6,0,0,5,0] [] [] t7867 = true := by
  dsimp only [t7867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21238_ok,t21239_ok,t21240_ok,t21241_ok,t21242_ok,t21243_ok]
  decide +kernel
def t7866 : CertTree := (.branch false t21232 [(2,t21233),(5,t21234),(6,t21235),(7,t21236),(9,t21237)])
theorem t7866_ok : checkTreeNode 11 72 7 [1,3,0,2,6,0,0,0,5,0] [] [] t7866 = true := by
  dsimp only [t7866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21232_ok,t21233_ok,t21234_ok,t21235_ok,t21236_ok,t21237_ok]
  decide +kernel
end Pure11L72
