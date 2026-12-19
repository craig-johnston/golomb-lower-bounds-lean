import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228875 : CertTree := (.conflictDup 4 7 7 10)
theorem t228875_ok : checkTreeNode 11 72 17 [1,3,10,11,8,9,6,16,2,5] [12] [] t228875 = true := by
  decide +kernel
def t228874 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228874_ok : checkTreeNode 11 72 17 [1,3,10,11,8,9,6,0,2,5] [16,12] [] t228874 = true := by
  decide +kernel
def t226549 : CertTree := (.conflictDup 1 4 7 10)
theorem t226549_ok : checkTreeNode 11 72 16 [1,4,15,3,6,7,11,12,2,8] [] [] t226549 = true := by
  decide +kernel
def t226548 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226548_ok : checkTreeNode 11 72 16 [1,4,0,3,6,7,11,12,2,8] [15] [] t226548 = true := by
  decide +kernel
def t226513 : CertTree := (.branch false t228874 [(7,t228875)])
theorem t226513_ok : checkTreeNode 11 72 16 [1,3,10,11,8,9,6,0,2,5] [12] [] t226513 = true := by
  dsimp only [t226513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228874_ok,t228875_ok]
  decide +kernel
def t221947 : CertTree := (.branch false t226548 [(2,t226549)])
theorem t221947_ok : checkTreeNode 11 72 15 [1,4,0,3,6,7,11,12,2,8] [] [] t221947 = true := by
  dsimp only [t221947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226548_ok,t226549_ok]
  decide +kernel
def t221890 : CertTree := (.advance 5 7 t226513)
theorem t221890_ok : checkTreeNode 11 72 15 [1,3,10,11,8,9,6,0,2,5] [12] [] t221890 = true := by
  dsimp only [t221890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226513_ok]
  decide +kernel
def t221889 : CertTree := (.conflictDup 0 4 7 10)
theorem t221889_ok : checkTreeNode 11 72 15 [1,3,8,9,13,10,6,14,2,5] [] [] t221889 = true := by
  decide +kernel
def t221888 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t221888_ok : checkTreeNode 11 72 15 [1,3,8,9,13,10,6,0,2,5] [14] [] t221888 = true := by
  decide +kernel
def t211184 : CertTree := (.conflictDup 2 5 7 10)
theorem t211184_ok : checkTreeNode 11 72 14 [1,4,13,3,6,11,7,12,2,8] [] [] t211184 = true := by
  decide +kernel
def t211183 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211183_ok : checkTreeNode 11 72 14 [1,4,0,3,6,11,7,12,2,8] [13] [] t211183 = true := by
  decide +kernel
def t211182 : CertTree := (.advance 7 9 t221947)
theorem t211182_ok : checkTreeNode 11 72 14 [1,4,0,3,6,7,11,12,2,8] [] [] t211182 = true := by
  dsimp only [t211182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221947_ok]
  decide +kernel
def t211101 : CertTree := (.conflictDup 1 3 6 9)
theorem t211101_ok : checkTreeNode 11 72 14 [1,3,13,9,11,12,6,8,2,5] [] [] t211101 = true := by
  decide +kernel
def t211100 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211100_ok : checkTreeNode 11 72 14 [1,3,0,9,11,12,6,8,2,5] [13] [] t211100 = true := by
  decide +kernel
def t211099 : CertTree := (.conflictDup 1 3 7 9)
theorem t211099_ok : checkTreeNode 11 72 14 [1,3,12,10,9,8,6,13,2,5] [11] [] t211099 = true := by
  decide +kernel
def t211098 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211098_ok : checkTreeNode 11 72 14 [1,3,12,10,9,8,6,0,2,5] [13,11] [] t211098 = true := by
  decide +kernel
def t211097 : CertTree := (.conflictDup 0 3 7 10)
theorem t211097_ok : checkTreeNode 11 72 14 [1,3,13,9,11,8,6,10,2,5] [] [] t211097 = true := by
  decide +kernel
def t211096 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t211096_ok : checkTreeNode 11 72 14 [1,3,0,9,11,8,6,10,2,5] [13] [] t211096 = true := by
  decide +kernel
def t211095 : CertTree := (.advance 0 3 t221890)
theorem t211095_ok : checkTreeNode 11 72 14 [1,3,10,11,8,9,6,0,2,5] [12] [] t211095 = true := by
  dsimp only [t211095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221890_ok]
  decide +kernel
def t211094 : CertTree := (.conflictDup 0 3 7 10)
theorem t211094_ok : checkTreeNode 11 72 14 [1,3,13,8,11,9,6,10,2,5] [] [] t211094 = true := by
  decide +kernel
def t211093 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t211093_ok : checkTreeNode 11 72 14 [1,3,0,8,11,9,6,10,2,5] [13] [] t211093 = true := by
  decide +kernel
def t211092 : CertTree := (.conflictDup 5 7 7 9)
theorem t211092_ok : checkTreeNode 11 72 14 [1,3,8,0,10,9,6,13,2,5] [] [] t211092 = true := by
  decide +kernel
def t211091 : CertTree := (.conflictDup 0 4 4 7)
theorem t211091_ok : checkTreeNode 11 72 14 [1,3,8,13,10,9,6,0,2,5] [] [] t211091 = true := by
  decide +kernel
def t211090 : CertTree := (.dual 1 [] [])
theorem t211090_ok : checkTreeNode 11 72 14 [1,3,8,0,10,9,6,0,2,5] [13] [] t211090 = true := by
  decide +kernel
def t211089 : CertTree := (.conflictDup 5 7 7 9)
theorem t211089_ok : checkTreeNode 11 72 14 [1,3,8,10,0,9,6,13,2,5] [] [] t211089 = true := by
  decide +kernel
def t211088 : CertTree := (.conflictDup 0 4 4 6)
theorem t211088_ok : checkTreeNode 11 72 14 [1,3,8,10,13,9,6,0,2,5] [] [] t211088 = true := by
  decide +kernel
def t211087 : CertTree := (.dual 1 [] [])
theorem t211087_ok : checkTreeNode 11 72 14 [1,3,8,10,0,9,6,0,2,5] [13] [] t211087 = true := by
  decide +kernel
def t211086 : CertTree := (.conflictDup 4 6 6 8)
theorem t211086_ok : checkTreeNode 11 72 14 [1,3,8,0,9,10,6,13,2,5] [] [] t211086 = true := by
  decide +kernel
def t211085 : CertTree := (.conflictDup 0 4 4 7)
theorem t211085_ok : checkTreeNode 11 72 14 [1,3,8,13,9,10,6,0,2,5] [] [] t211085 = true := by
  decide +kernel
def t211084 : CertTree := (.dual 1 [] [])
theorem t211084_ok : checkTreeNode 11 72 14 [1,3,8,0,9,10,6,0,2,5] [13] [] t211084 = true := by
  decide +kernel
def t211083 : CertTree := (.conflictDup 1 4 6 9)
theorem t211083_ok : checkTreeNode 11 72 14 [1,3,8,10,9,0,6,13,2,5] [] [] t211083 = true := by
  decide +kernel
def t211082 : CertTree := (.conflictDup 3 5 5 7)
theorem t211082_ok : checkTreeNode 11 72 14 [1,3,8,10,9,13,6,0,2,5] [] [] t211082 = true := by
  decide +kernel
def t211081 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t211081_ok : checkTreeNode 11 72 14 [1,3,8,10,9,0,6,0,2,5] [13] [] t211081 = true := by
  decide +kernel
def t211080 : CertTree := (.conflictDup 1 4 7 10)
theorem t211080_ok : checkTreeNode 11 72 14 [1,3,8,9,0,10,6,13,2,5] [] [] t211080 = true := by
  decide +kernel
def t211079 : CertTree := (.branch false t221888 [(7,t221889)])
theorem t211079_ok : checkTreeNode 11 72 14 [1,3,8,9,13,10,6,0,2,5] [] [] t211079 = true := by
  dsimp only [t211079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221888_ok,t221889_ok]
  decide +kernel
def t211078 : CertTree := (.dual 1 [] [])
theorem t211078_ok : checkTreeNode 11 72 14 [1,3,8,9,0,10,6,0,2,5] [13] [] t211078 = true := by
  decide +kernel
def t211077 : CertTree := (.conflictDup 1 4 7 10)
theorem t211077_ok : checkTreeNode 11 72 14 [1,3,8,9,10,0,6,13,2,5] [] [] t211077 = true := by
  decide +kernel
def t211076 : CertTree := (.conflictDup 3 5 5 7)
theorem t211076_ok : checkTreeNode 11 72 14 [1,3,8,9,10,13,6,0,2,5] [] [] t211076 = true := by
  decide +kernel
def t211075 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t211075_ok : checkTreeNode 11 72 14 [1,3,8,9,10,0,6,0,2,5] [13] [] t211075 = true := by
  decide +kernel
def t190155 : CertTree := (.conflictDup 3 6 7 10)
theorem t190155_ok : checkTreeNode 11 72 13 [1,4,0,3,6,12,7,11,2,8] [] [] t190155 = true := by
  decide +kernel
def t190154 : CertTree := (.conflictDup 2 5 7 10)
theorem t190154_ok : checkTreeNode 11 72 13 [1,4,12,3,6,0,7,11,2,8] [] [] t190154 = true := by
  decide +kernel
def t190153 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190153_ok : checkTreeNode 11 72 13 [1,4,0,3,6,0,7,11,2,8] [12] [] t190153 = true := by
  decide +kernel
def t190152 : CertTree := (.branch false t211183 [(2,t211184)])
theorem t190152_ok : checkTreeNode 11 72 13 [1,4,0,3,6,11,7,12,2,8] [] [] t190152 = true := by
  dsimp only [t190152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211183_ok,t211184_ok]
  decide +kernel
def t190151 : CertTree := (.conflictDup 0 3 4 6)
theorem t190151_ok : checkTreeNode 11 72 13 [1,4,12,3,6,11,7,0,2,8] [] [] t190151 = true := by
  decide +kernel
def t190150 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190150_ok : checkTreeNode 11 72 13 [1,4,0,3,6,11,7,0,2,8] [12] [] t190150 = true := by
  decide +kernel
def t190149 : CertTree := (.advance 4 6 t211182)
theorem t190149_ok : checkTreeNode 11 72 13 [1,4,0,3,6,7,11,12,2,8] [] [] t190149 = true := by
  dsimp only [t190149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211182_ok]
  decide +kernel
def t190148 : CertTree := (.conflictDup 1 3 3 6)
theorem t190148_ok : checkTreeNode 11 72 13 [1,4,12,3,6,7,11,0,2,8] [] [] t190148 = true := by
  decide +kernel
def t190147 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190147_ok : checkTreeNode 11 72 13 [1,4,0,3,6,7,11,0,2,8] [12] [] t190147 = true := by
  decide +kernel
def t190060 : CertTree := (.branch false t211100 [(2,t211101)])
theorem t190060_ok : checkTreeNode 11 72 13 [1,3,0,9,11,12,6,8,2,5] [] [] t190060 = true := by
  dsimp only [t190060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211100_ok,t211101_ok]
  decide +kernel
def t190059 : CertTree := (.conflictDup 1 3 7 10)
theorem t190059_ok : checkTreeNode 11 72 13 [1,3,12,9,11,0,6,8,2,5] [] [] t190059 = true := by
  decide +kernel
def t190058 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190058_ok : checkTreeNode 11 72 13 [1,3,0,9,11,0,6,8,2,5] [12] [] t190058 = true := by
  decide +kernel
def t190057 : CertTree := (.conflictDup 3 5 6 10)
theorem t190057_ok : checkTreeNode 11 72 13 [1,3,0,12,10,8,6,9,2,5] [] [] t190057 = true := by
  decide +kernel
def t190056 : CertTree := (.conflictDup 0 3 7 10)
theorem t190056_ok : checkTreeNode 11 72 13 [1,3,12,0,10,8,6,9,2,5] [] [] t190056 = true := by
  decide +kernel
def t190055 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t190055_ok : checkTreeNode 11 72 13 [1,3,0,0,10,8,6,9,2,5] [12] [] t190055 = true := by
  decide +kernel
def t190054 : CertTree := (.conflictDup 3 5 6 10)
theorem t190054_ok : checkTreeNode 11 72 13 [1,3,0,10,12,8,6,9,2,5] [] [] t190054 = true := by
  decide +kernel
def t190053 : CertTree := (.conflictDup 0 3 7 10)
theorem t190053_ok : checkTreeNode 11 72 13 [1,3,12,10,0,8,6,9,2,5] [] [] t190053 = true := by
  decide +kernel
def t190052 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190052_ok : checkTreeNode 11 72 13 [1,3,0,10,0,8,6,9,2,5] [12] [] t190052 = true := by
  decide +kernel
def t190051 : CertTree := (.conflictDup 3 5 7 10)
theorem t190051_ok : checkTreeNode 11 72 13 [1,3,0,10,9,8,6,12,2,5] [11] [] t190051 = true := by
  decide +kernel
def t190050 : CertTree := (.branch false t211098 [(7,t211099)])
theorem t190050_ok : checkTreeNode 11 72 13 [1,3,12,10,9,8,6,0,2,5] [11] [] t190050 = true := by
  dsimp only [t190050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211098_ok,t211099_ok]
  decide +kernel
def t190049 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190049_ok : checkTreeNode 11 72 13 [1,3,0,10,9,8,6,0,2,5] [12,11] [] t190049 = true := by
  decide +kernel
def t190048 : CertTree := (.branch false t211096 [(2,t211097)])
theorem t190048_ok : checkTreeNode 11 72 13 [1,3,0,9,11,8,6,10,2,5] [] [] t190048 = true := by
  dsimp only [t190048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211096_ok,t211097_ok]
  decide +kernel
def t190047 : CertTree := (.conflictDup 3 5 7 10)
theorem t190047_ok : checkTreeNode 11 72 13 [1,3,0,9,10,8,6,12,2,5] [11] [] t190047 = true := by
  decide +kernel
def t190046 : CertTree := (.conflictDup 1 4 4 7)
theorem t190046_ok : checkTreeNode 11 72 13 [1,3,12,9,10,8,6,0,2,5] [11] [] t190046 = true := by
  decide +kernel
def t190045 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190045_ok : checkTreeNode 11 72 13 [1,3,0,9,10,8,6,0,2,5] [12,11] [] t190045 = true := by
  decide +kernel
def t190044 : CertTree := (.conflictDup 3 5 5 7)
theorem t190044_ok : checkTreeNode 11 72 13 [1,3,0,10,8,12,6,9,2,5] [] [] t190044 = true := by
  decide +kernel
def t190043 : CertTree := (.conflictDup 0 3 7 10)
theorem t190043_ok : checkTreeNode 11 72 13 [1,3,12,10,8,0,6,9,2,5] [] [] t190043 = true := by
  decide +kernel
def t190042 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t190042_ok : checkTreeNode 11 72 13 [1,3,0,10,8,0,6,9,2,5] [12] [] t190042 = true := by
  decide +kernel
def t190041 : CertTree := (.conflictDup 3 5 6 8)
theorem t190041_ok : checkTreeNode 11 72 13 [1,3,0,10,8,9,6,12,2,5] [11] [] t190041 = true := by
  decide +kernel
def t190040 : CertTree := (.conflictDup 1 3 5 7)
theorem t190040_ok : checkTreeNode 11 72 13 [1,3,12,10,8,9,6,0,2,5] [11] [] t190040 = true := by
  decide +kernel
def t190039 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190039_ok : checkTreeNode 11 72 13 [1,3,0,10,8,9,6,0,2,5] [12,11] [] t190039 = true := by
  decide +kernel
def t190038 : CertTree := (.conflictDup 3 5 7 10)
theorem t190038_ok : checkTreeNode 11 72 13 [1,3,10,11,8,9,6,12,2,5] [] [] t190038 = true := by
  decide +kernel
def t190037 : CertTree := (.advance 1 3 t211095)
theorem t190037_ok : checkTreeNode 11 72 13 [1,3,10,11,8,9,6,0,2,5] [12] [] t190037 = true := by
  dsimp only [t190037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211095_ok]
  decide +kernel
def t190036 : CertTree := (.conflictDup 4 6 6 8)
theorem t190036_ok : checkTreeNode 11 72 13 [1,3,0,9,8,10,6,12,2,5] [11] [] t190036 = true := by
  decide +kernel
def t190035 : CertTree := (.conflictDup 0 3 5 7)
theorem t190035_ok : checkTreeNode 11 72 13 [1,3,12,9,8,10,6,0,2,5] [11] [] t190035 = true := by
  decide +kernel
def t190034 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190034_ok : checkTreeNode 11 72 13 [1,3,0,9,8,10,6,0,2,5] [12,11] [] t190034 = true := by
  decide +kernel
def t190033 : CertTree := (.conflictDup 4 6 6 10)
theorem t190033_ok : checkTreeNode 11 72 13 [1,3,0,8,10,12,6,9,2,5] [] [] t190033 = true := by
  decide +kernel
def t190032 : CertTree := (.conflictDup 0 3 7 10)
theorem t190032_ok : checkTreeNode 11 72 13 [1,3,12,8,10,0,6,9,2,5] [] [] t190032 = true := by
  decide +kernel
def t190031 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t190031_ok : checkTreeNode 11 72 13 [1,3,0,8,10,0,6,9,2,5] [12] [] t190031 = true := by
  decide +kernel
def t190030 : CertTree := (.branch false t211093 [(2,t211094)])
theorem t190030_ok : checkTreeNode 11 72 13 [1,3,0,8,11,9,6,10,2,5] [] [] t190030 = true := by
  dsimp only [t190030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211093_ok,t211094_ok]
  decide +kernel
def t190029 : CertTree := (.conflictDup 4 6 7 10)
theorem t190029_ok : checkTreeNode 11 72 13 [1,3,0,8,10,9,6,12,2,5] [11] [] t190029 = true := by
  decide +kernel
def t190028 : CertTree := (.conflictDup 1 3 5 7)
theorem t190028_ok : checkTreeNode 11 72 13 [1,3,12,8,10,9,6,0,2,5] [11] [] t190028 = true := by
  decide +kernel
def t190027 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190027_ok : checkTreeNode 11 72 13 [1,3,0,8,10,9,6,0,2,5] [12,11] [] t190027 = true := by
  decide +kernel
def t190026 : CertTree := (.conflictDup 3 5 7 10)
theorem t190026_ok : checkTreeNode 11 72 13 [1,3,10,8,11,9,6,12,2,5] [] [] t190026 = true := by
  decide +kernel
def t190025 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t190025_ok : checkTreeNode 11 72 13 [1,3,10,8,11,9,6,0,2,5] [12] [] t190025 = true := by
  decide +kernel
def t190024 : CertTree := (.conflictDup 4 6 7 10)
theorem t190024_ok : checkTreeNode 11 72 13 [1,3,0,8,9,10,6,12,2,5] [11] [] t190024 = true := by
  decide +kernel
def t190023 : CertTree := (.conflictDup 0 3 5 7)
theorem t190023_ok : checkTreeNode 11 72 13 [1,3,12,8,9,10,6,0,2,5] [11] [] t190023 = true := by
  decide +kernel
def t190022 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190022_ok : checkTreeNode 11 72 13 [1,3,0,8,9,10,6,0,2,5] [12,11] [] t190022 = true := by
  decide +kernel
def t190021 : CertTree := (.branch false t211090 [(3,t211091),(7,t211092)])
theorem t190021_ok : checkTreeNode 11 72 13 [1,3,8,0,10,9,6,0,2,5] [] [] t190021 = true := by
  dsimp only [t190021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211090_ok,t211091_ok,t211092_ok]
  decide +kernel
def t190020 : CertTree := (.branch false t211087 [(4,t211088),(7,t211089)])
theorem t190020_ok : checkTreeNode 11 72 13 [1,3,8,10,0,9,6,0,2,5] [] [] t190020 = true := by
  dsimp only [t190020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211087_ok,t211088_ok,t211089_ok]
  decide +kernel
def t190019 : CertTree := (.branch false t211084 [(3,t211085),(7,t211086)])
theorem t190019_ok : checkTreeNode 11 72 13 [1,3,8,0,9,10,6,0,2,5] [] [] t190019 = true := by
  dsimp only [t190019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211084_ok,t211085_ok,t211086_ok]
  decide +kernel
def t190018 : CertTree := (.branch false t211081 [(5,t211082),(7,t211083)])
theorem t190018_ok : checkTreeNode 11 72 13 [1,3,8,10,9,0,6,0,2,5] [] [] t190018 = true := by
  dsimp only [t190018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211081_ok,t211082_ok,t211083_ok]
  decide +kernel
def t190017 : CertTree := (.branch false t211078 [(4,t211079),(7,t211080)])
theorem t190017_ok : checkTreeNode 11 72 13 [1,3,8,9,0,10,6,0,2,5] [] [] t190017 = true := by
  dsimp only [t190017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211078_ok,t211079_ok,t211080_ok]
  decide +kernel
def t190016 : CertTree := (.branch false t211075 [(5,t211076),(7,t211077)])
theorem t190016_ok : checkTreeNode 11 72 13 [1,3,8,9,10,0,6,0,2,5] [] [] t190016 = true := by
  dsimp only [t190016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211075_ok,t211076_ok,t211077_ok]
  decide +kernel
def t160360 : CertTree := (.branch false t190153 [(2,t190154),(5,t190155)])
theorem t160360_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,7,11,2,8] [] [] t160360 = true := by
  dsimp only [t160360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190153_ok,t190154_ok,t190155_ok]
  decide +kernel
def t160359 : CertTree := (.branch false t190150 [(2,t190151),(7,t190152)])
theorem t160359_ok : checkTreeNode 11 72 12 [1,4,0,3,6,11,7,0,2,8] [] [] t160359 = true := by
  dsimp only [t160359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190150_ok,t190151_ok,t190152_ok]
  decide +kernel
def t160358 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t160358_ok : checkTreeNode 11 72 12 [1,4,11,3,6,0,7,0,2,8] [] [] t160358 = true := by
  decide +kernel
def t160357 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t160357_ok : checkTreeNode 11 72 12 [1,4,0,3,6,0,7,0,2,8] [11] [] t160357 = true := by
  decide +kernel
def t160356 : CertTree := (.conflictDup 4 6 7 9)
theorem t160356_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,0,11,2,8] [] [] t160356 = true := by
  decide +kernel
def t160355 : CertTree := (.branch false t190147 [(2,t190148),(7,t190149)])
theorem t160355_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,11,0,2,8] [] [] t160355 = true := by
  dsimp only [t160355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190147_ok,t190148_ok,t190149_ok]
  decide +kernel
def t160354 : CertTree := (.conflictDup 0 3 3 6)
theorem t160354_ok : checkTreeNode 11 72 12 [1,4,11,3,6,7,0,0,2,8] [] [] t160354 = true := by
  decide +kernel
def t160353 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t160353_ok : checkTreeNode 11 72 12 [1,4,0,3,6,7,0,0,2,8] [11] [] t160353 = true := by
  decide +kernel
def t160240 : CertTree := (.dual 3 [(1,p 0x294a1c318818c2)] [])
theorem t160240_ok : checkTreeNode 11 72 12 [1,3,0,9,0,11,6,8,2,5] [] [] t160240 = true := by
  decide +kernel
def t160239 : CertTree := (.branch false t190058 [(2,t190059),(5,t190060)])
theorem t160239_ok : checkTreeNode 11 72 12 [1,3,0,9,11,0,6,8,2,5] [] [] t160239 = true := by
  dsimp only [t160239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190058_ok,t190059_ok,t190060_ok]
  decide +kernel
def t160238 : CertTree := (.conflictDup 0 3 7 10)
theorem t160238_ok : checkTreeNode 11 72 12 [1,3,11,9,0,0,6,8,2,5] [] [] t160238 = true := by
  decide +kernel
def t160237 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t160237_ok : checkTreeNode 11 72 12 [1,3,0,9,0,0,6,8,2,5] [11] [] t160237 = true := by
  decide +kernel
def t160236 : CertTree := (.branch false t190055 [(2,t190056),(3,t190057)])
theorem t160236_ok : checkTreeNode 11 72 12 [1,3,0,0,10,8,6,9,2,5] [] [] t160236 = true := by
  dsimp only [t160236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190055_ok,t190056_ok,t190057_ok]
  decide +kernel
def t160235 : CertTree := (.branch false t190052 [(2,t190053),(4,t190054)])
theorem t160235_ok : checkTreeNode 11 72 12 [1,3,0,10,0,8,6,9,2,5] [] [] t160235 = true := by
  dsimp only [t160235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190052_ok,t190053_ok,t190054_ok]
  decide +kernel
def t160234 : CertTree := (.conflictDup 3 5 6 9)
theorem t160234_ok : checkTreeNode 11 72 12 [1,3,0,10,9,8,6,11,2,5] [] [] t160234 = true := by
  decide +kernel
def t160233 : CertTree := (.conflictDup 1 3 5 7)
theorem t160233_ok : checkTreeNode 11 72 12 [1,3,11,10,9,8,6,0,2,5] [] [] t160233 = true := by
  decide +kernel
def t160232 : CertTree := (.branch false t190049 [(2,t190050),(7,t190051)])
theorem t160232_ok : checkTreeNode 11 72 12 [1,3,0,10,9,8,6,0,2,5] [11] [] t160232 = true := by
  dsimp only [t160232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190049_ok,t190050_ok,t190051_ok]
  decide +kernel
def t160231 : CertTree := (.advance 7 9 t190048)
theorem t160231_ok : checkTreeNode 11 72 12 [1,3,0,9,11,8,6,10,2,5] [] [] t160231 = true := by
  dsimp only [t160231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190048_ok]
  decide +kernel
def t160230 : CertTree := (.conflictDup 1 4 6 10)
theorem t160230_ok : checkTreeNode 11 72 12 [1,3,11,9,0,8,6,10,2,5] [] [] t160230 = true := by
  decide +kernel
def t160229 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160229_ok : checkTreeNode 11 72 12 [1,3,0,9,0,8,6,10,2,5] [11] [] t160229 = true := by
  decide +kernel
def t160228 : CertTree := (.conflictDup 4 6 7 10)
theorem t160228_ok : checkTreeNode 11 72 12 [1,3,0,9,10,8,6,11,2,5] [] [] t160228 = true := by
  decide +kernel
def t160227 : CertTree := (.conflictDup 1 3 5 7)
theorem t160227_ok : checkTreeNode 11 72 12 [1,3,11,9,10,8,6,0,2,5] [] [] t160227 = true := by
  decide +kernel
def t160226 : CertTree := (.branch false t190045 [(2,t190046),(7,t190047)])
theorem t160226_ok : checkTreeNode 11 72 12 [1,3,0,9,10,8,6,0,2,5] [11] [] t160226 = true := by
  dsimp only [t160226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190045_ok,t190046_ok,t190047_ok]
  decide +kernel
def t160225 : CertTree := (.conflictDup 4 6 7 10)
theorem t160225_ok : checkTreeNode 11 72 12 [1,3,9,0,10,8,6,11,2,5] [] [] t160225 = true := by
  decide +kernel
def t160224 : CertTree := (.conflictDup 0 4 4 7)
theorem t160224_ok : checkTreeNode 11 72 12 [1,3,9,11,10,8,6,0,2,5] [] [] t160224 = true := by
  decide +kernel
def t160223 : CertTree := (.dual 10003 [(1429,p 0x2a520e2106162106),(4285,p 0x2108)] [])
theorem t160223_ok : checkTreeNode 11 72 12 [1,3,9,0,10,8,6,0,2,5] [11] [] t160223 = true := by
  decide +kernel
def t160222 : CertTree := (.conflictDup 0 3 7 9)
theorem t160222_ok : checkTreeNode 11 72 12 [1,3,9,10,0,8,6,11,2,5] [] [] t160222 = true := by
  decide +kernel
def t160221 : CertTree := (.conflictDup 2 4 4 6)
theorem t160221_ok : checkTreeNode 11 72 12 [1,3,9,10,11,8,6,0,2,5] [] [] t160221 = true := by
  decide +kernel
def t160220 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t160220_ok : checkTreeNode 11 72 12 [1,3,9,10,0,8,6,0,2,5] [11] [] t160220 = true := by
  decide +kernel
def t160219 : CertTree := (.branch false t190042 [(2,t190043),(5,t190044)])
theorem t160219_ok : checkTreeNode 11 72 12 [1,3,0,10,8,0,6,9,2,5] [] [] t160219 = true := by
  dsimp only [t160219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190042_ok,t190043_ok,t190044_ok]
  decide +kernel
def t160218 : CertTree := (.conflictDup 3 5 7 10)
theorem t160218_ok : checkTreeNode 11 72 12 [1,3,0,10,8,9,6,11,2,5] [] [] t160218 = true := by
  decide +kernel
def t160217 : CertTree := (.conflictDup 0 3 5 7)
theorem t160217_ok : checkTreeNode 11 72 12 [1,3,11,10,8,9,6,0,2,5] [] [] t160217 = true := by
  decide +kernel
def t160216 : CertTree := (.branch false t190039 [(2,t190040),(7,t190041)])
theorem t160216_ok : checkTreeNode 11 72 12 [1,3,0,10,8,9,6,0,2,5] [11] [] t160216 = true := by
  dsimp only [t160216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190039_ok,t190040_ok,t190041_ok]
  decide +kernel
def t160215 : CertTree := (.conflictDup 1 3 7 9)
theorem t160215_ok : checkTreeNode 11 72 12 [1,3,10,0,8,9,6,11,2,5] [] [] t160215 = true := by
  decide +kernel
def t160214 : CertTree := (.branch false t190037 [(7,t190038)])
theorem t160214_ok : checkTreeNode 11 72 12 [1,3,10,11,8,9,6,0,2,5] [] [] t160214 = true := by
  dsimp only [t160214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190037_ok,t190038_ok]
  decide +kernel
def t160213 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t160213_ok : checkTreeNode 11 72 12 [1,3,10,0,8,9,6,0,2,5] [11] [] t160213 = true := by
  decide +kernel
def t160212 : CertTree := (.conflictDup 4 6 7 10)
theorem t160212_ok : checkTreeNode 11 72 12 [1,3,0,9,8,10,6,11,2,5] [] [] t160212 = true := by
  decide +kernel
def t160211 : CertTree := (.conflictDup 0 4 4 7)
theorem t160211_ok : checkTreeNode 11 72 12 [1,3,11,9,8,10,6,0,2,5] [] [] t160211 = true := by
  decide +kernel
def t160210 : CertTree := (.branch false t190034 [(2,t190035),(7,t190036)])
theorem t160210_ok : checkTreeNode 11 72 12 [1,3,0,9,8,10,6,0,2,5] [11] [] t160210 = true := by
  dsimp only [t160210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190034_ok,t190035_ok,t190036_ok]
  decide +kernel
def t160209 : CertTree := (.conflictDup 1 3 7 9)
theorem t160209_ok : checkTreeNode 11 72 12 [1,3,10,9,8,0,6,11,2,5] [] [] t160209 = true := by
  decide +kernel
def t160208 : CertTree := (.conflictDup 3 5 5 7)
theorem t160208_ok : checkTreeNode 11 72 12 [1,3,10,9,8,11,6,0,2,5] [] [] t160208 = true := by
  decide +kernel
def t160207 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t160207_ok : checkTreeNode 11 72 12 [1,3,10,9,8,0,6,0,2,5] [11] [] t160207 = true := by
  decide +kernel
def t160206 : CertTree := (.conflictDup 4 6 7 10)
theorem t160206_ok : checkTreeNode 11 72 12 [1,3,9,0,8,10,6,11,2,5] [] [] t160206 = true := by
  decide +kernel
def t160205 : CertTree := (.conflictDup 0 4 4 7)
theorem t160205_ok : checkTreeNode 11 72 12 [1,3,9,11,8,10,6,0,2,5] [] [] t160205 = true := by
  decide +kernel
def t160204 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t160204_ok : checkTreeNode 11 72 12 [1,3,9,0,8,10,6,0,2,5] [11] [] t160204 = true := by
  decide +kernel
def t160203 : CertTree := (.conflictDup 3 5 7 10)
theorem t160203_ok : checkTreeNode 11 72 12 [1,3,9,10,8,0,6,11,2,5] [] [] t160203 = true := by
  decide +kernel
def t160202 : CertTree := (.conflictDup 2 4 4 6)
theorem t160202_ok : checkTreeNode 11 72 12 [1,3,9,10,8,11,6,0,2,5] [] [] t160202 = true := by
  decide +kernel
def t160201 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t160201_ok : checkTreeNode 11 72 12 [1,3,9,10,8,0,6,0,2,5] [11] [] t160201 = true := by
  decide +kernel
def t160200 : CertTree := (.branch false t190031 [(2,t190032),(5,t190033)])
theorem t160200_ok : checkTreeNode 11 72 12 [1,3,0,8,10,0,6,9,2,5] [] [] t160200 = true := by
  dsimp only [t160200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190031_ok,t190032_ok,t190033_ok]
  decide +kernel
def t160199 : CertTree := (.advance 7 9 t190030)
theorem t160199_ok : checkTreeNode 11 72 12 [1,3,0,8,11,9,6,10,2,5] [] [] t160199 = true := by
  dsimp only [t160199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190030_ok]
  decide +kernel
def t160198 : CertTree := (.conflictDup 0 4 6 10)
theorem t160198_ok : checkTreeNode 11 72 12 [1,3,11,8,0,9,6,10,2,5] [] [] t160198 = true := by
  decide +kernel
def t160197 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160197_ok : checkTreeNode 11 72 12 [1,3,0,8,0,9,6,10,2,5] [11] [] t160197 = true := by
  decide +kernel
def t160196 : CertTree := (.conflictDup 3 5 7 10)
theorem t160196_ok : checkTreeNode 11 72 12 [1,3,0,8,10,9,6,11,2,5] [] [] t160196 = true := by
  decide +kernel
def t160195 : CertTree := (.conflictDup 0 3 5 7)
theorem t160195_ok : checkTreeNode 11 72 12 [1,3,11,8,10,9,6,0,2,5] [] [] t160195 = true := by
  decide +kernel
def t160194 : CertTree := (.branch false t190027 [(2,t190028),(7,t190029)])
theorem t160194_ok : checkTreeNode 11 72 12 [1,3,0,8,10,9,6,0,2,5] [11] [] t160194 = true := by
  dsimp only [t160194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190027_ok,t190028_ok,t190029_ok]
  decide +kernel
def t160193 : CertTree := (.conflictDup 2 4 7 10)
theorem t160193_ok : checkTreeNode 11 72 12 [1,3,10,8,0,9,6,11,2,5] [] [] t160193 = true := by
  decide +kernel
def t160192 : CertTree := (.branch false t190025 [(7,t190026)])
theorem t160192_ok : checkTreeNode 11 72 12 [1,3,10,8,11,9,6,0,2,5] [] [] t160192 = true := by
  dsimp only [t160192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190025_ok,t190026_ok]
  decide +kernel
def t160191 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t160191_ok : checkTreeNode 11 72 12 [1,3,10,8,0,9,6,0,2,5] [11] [] t160191 = true := by
  decide +kernel
def t160190 : CertTree := (.conflictDup 4 6 6 9)
theorem t160190_ok : checkTreeNode 11 72 12 [1,3,0,8,9,10,6,11,2,5] [] [] t160190 = true := by
  decide +kernel
def t160189 : CertTree := (.conflictDup 2 4 4 6)
theorem t160189_ok : checkTreeNode 11 72 12 [1,3,11,8,9,10,6,0,2,5] [] [] t160189 = true := by
  decide +kernel
def t160188 : CertTree := (.branch false t190022 [(2,t190023),(7,t190024)])
theorem t160188_ok : checkTreeNode 11 72 12 [1,3,0,8,9,10,6,0,2,5] [11] [] t160188 = true := by
  dsimp only [t160188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190022_ok,t190023_ok,t190024_ok]
  decide +kernel
def t160187 : CertTree := (.conflictDup 2 4 7 10)
theorem t160187_ok : checkTreeNode 11 72 12 [1,3,10,8,9,0,6,11,2,5] [] [] t160187 = true := by
  decide +kernel
def t160186 : CertTree := (.conflictDup 3 5 5 7)
theorem t160186_ok : checkTreeNode 11 72 12 [1,3,10,8,9,11,6,0,2,5] [] [] t160186 = true := by
  decide +kernel
def t160185 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t160185_ok : checkTreeNode 11 72 12 [1,3,10,8,9,0,6,0,2,5] [11] [] t160185 = true := by
  decide +kernel
def t160184 : CertTree := (.conflictDup 0 3 7 9)
theorem t160184_ok : checkTreeNode 11 72 12 [1,3,9,8,0,10,6,11,2,5] [] [] t160184 = true := by
  decide +kernel
def t160183 : CertTree := (.conflictDup 0 4 4 6)
theorem t160183_ok : checkTreeNode 11 72 12 [1,3,9,8,11,10,6,0,2,5] [] [] t160183 = true := by
  decide +kernel
def t160182 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t160182_ok : checkTreeNode 11 72 12 [1,3,9,8,0,10,6,0,2,5] [11] [] t160182 = true := by
  decide +kernel
def t160181 : CertTree := (.conflictDup 3 5 7 10)
theorem t160181_ok : checkTreeNode 11 72 12 [1,3,9,8,10,0,6,11,2,5] [] [] t160181 = true := by
  decide +kernel
def t160180 : CertTree := (.conflictDup 2 4 5 7)
theorem t160180_ok : checkTreeNode 11 72 12 [1,3,9,8,10,11,6,0,2,5] [] [] t160180 = true := by
  decide +kernel
def t160179 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t160179_ok : checkTreeNode 11 72 12 [1,3,9,8,10,0,6,0,2,5] [11] [] t160179 = true := by
  decide +kernel
def t160178 : CertTree := (.advance 0 3 t190021)
theorem t160178_ok : checkTreeNode 11 72 12 [1,3,8,0,10,9,6,0,2,5] [] [] t160178 = true := by
  dsimp only [t160178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190021_ok]
  decide +kernel
def t160177 : CertTree := (.advance 0 3 t190020)
theorem t160177_ok : checkTreeNode 11 72 12 [1,3,8,10,0,9,6,0,2,5] [] [] t160177 = true := by
  dsimp only [t160177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190020_ok]
  decide +kernel
def t160176 : CertTree := (.advance 0 3 t190019)
theorem t160176_ok : checkTreeNode 11 72 12 [1,3,8,0,9,10,6,0,2,5] [] [] t160176 = true := by
  dsimp only [t160176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190019_ok]
  decide +kernel
def t160175 : CertTree := (.advance 0 3 t190018)
theorem t160175_ok : checkTreeNode 11 72 12 [1,3,8,10,9,0,6,0,2,5] [] [] t160175 = true := by
  dsimp only [t160175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190018_ok]
  decide +kernel
def t160174 : CertTree := (.advance 0 3 t190017)
theorem t160174_ok : checkTreeNode 11 72 12 [1,3,8,9,0,10,6,0,2,5] [] [] t160174 = true := by
  dsimp only [t160174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190017_ok]
  decide +kernel
def t160173 : CertTree := (.advance 0 3 t190016)
theorem t160173_ok : checkTreeNode 11 72 12 [1,3,8,9,10,0,6,0,2,5] [] [] t160173 = true := by
  dsimp only [t160173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190016_ok]
  decide +kernel
def t124068 : CertTree := (.branch false t160357 [(2,t160358),(5,t160359),(7,t160360)])
theorem t124068_ok : checkTreeNode 11 72 11 [1,4,0,3,6,0,7,0,2,8] [] [] t124068 = true := by
  dsimp only [t124068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160357_ok,t160358_ok,t160359_ok,t160360_ok]
  decide +kernel
def t124067 : CertTree := (.branch false t160353 [(2,t160354),(6,t160355),(7,t160356)])
theorem t124067_ok : checkTreeNode 11 72 11 [1,4,0,3,6,7,0,0,2,8] [] [] t124067 = true := by
  dsimp only [t124067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160353_ok,t160354_ok,t160355_ok,t160356_ok]
  decide +kernel
def t123884 : CertTree := (.branch false t160237 [(2,t160238),(4,t160239),(5,t160240)])
theorem t123884_ok : checkTreeNode 11 72 11 [1,3,0,9,0,0,6,8,2,5] [] [] t123884 = true := by
  dsimp only [t123884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160237_ok,t160238_ok,t160239_ok,t160240_ok]
  decide +kernel
def t123883 : CertTree := (.advance 7 9 t160236)
theorem t123883_ok : checkTreeNode 11 72 11 [1,3,0,0,10,8,6,9,2,5] [] [] t123883 = true := by
  dsimp only [t123883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160236_ok]
  decide +kernel
def t123882 : CertTree := (.advance 7 9 t160235)
theorem t123882_ok : checkTreeNode 11 72 11 [1,3,0,10,0,8,6,9,2,5] [] [] t123882 = true := by
  dsimp only [t123882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160235_ok]
  decide +kernel
def t123881 : CertTree := (.conflictDup 0 3 5 7)
theorem t123881_ok : checkTreeNode 11 72 11 [1,3,10,0,0,8,6,9,2,5] [] [] t123881 = true := by
  decide +kernel
def t123880 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t123880_ok : checkTreeNode 11 72 11 [1,3,0,0,0,8,6,9,2,5] [10] [] t123880 = true := by
  decide +kernel
def t123879 : CertTree := (.conflictDup 4 6 7 10)
theorem t123879_ok : checkTreeNode 11 72 11 [1,3,0,0,9,8,6,10,2,5] [] [] t123879 = true := by
  decide +kernel
def t123878 : CertTree := (.branch false t160232 [(2,t160233),(7,t160234)])
theorem t123878_ok : checkTreeNode 11 72 11 [1,3,0,10,9,8,6,0,2,5] [] [] t123878 = true := by
  dsimp only [t123878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160232_ok,t160233_ok,t160234_ok]
  decide +kernel
def t123877 : CertTree := (.conflictDup 0 3 5 7)
theorem t123877_ok : checkTreeNode 11 72 11 [1,3,10,0,9,8,6,0,2,5] [] [] t123877 = true := by
  decide +kernel
def t123876 : CertTree := (.dual 5 [(1,p 0xa92838b24318818c2),(1,p 0x1218c6)] [])
theorem t123876_ok : checkTreeNode 11 72 11 [1,3,0,0,9,8,6,0,2,5] [10] [] t123876 = true := by
  decide +kernel
def t123875 : CertTree := (.branch false t160229 [(2,t160230),(4,t160231)])
theorem t123875_ok : checkTreeNode 11 72 11 [1,3,0,9,0,8,6,10,2,5] [] [] t123875 = true := by
  dsimp only [t123875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160229_ok,t160230_ok,t160231_ok]
  decide +kernel
def t123874 : CertTree := (.branch false t160226 [(2,t160227),(7,t160228)])
theorem t123874_ok : checkTreeNode 11 72 11 [1,3,0,9,10,8,6,0,2,5] [] [] t123874 = true := by
  dsimp only [t123874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160226_ok,t160227_ok,t160228_ok]
  decide +kernel
def t123873 : CertTree := (.conflictDup 0 3 5 7)
theorem t123873_ok : checkTreeNode 11 72 11 [1,3,10,9,0,8,6,0,2,5] [] [] t123873 = true := by
  decide +kernel
def t123872 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t123872_ok : checkTreeNode 11 72 11 [1,3,0,9,0,8,6,0,2,5] [10] [] t123872 = true := by
  decide +kernel
def t123871 : CertTree := (.conflictDup 1 3 7 9)
theorem t123871_ok : checkTreeNode 11 72 11 [1,3,9,0,0,8,6,10,2,5] [] [] t123871 = true := by
  decide +kernel
def t123870 : CertTree := (.branch false t160223 [(3,t160224),(7,t160225)])
theorem t123870_ok : checkTreeNode 11 72 11 [1,3,9,0,10,8,6,0,2,5] [] [] t123870 = true := by
  dsimp only [t123870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160223_ok,t160224_ok,t160225_ok]
  decide +kernel
def t123869 : CertTree := (.branch false t160220 [(4,t160221),(7,t160222)])
theorem t123869_ok : checkTreeNode 11 72 11 [1,3,9,10,0,8,6,0,2,5] [] [] t123869 = true := by
  dsimp only [t123869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160220_ok,t160221_ok,t160222_ok]
  decide +kernel
def t123868 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t123868_ok : checkTreeNode 11 72 11 [1,3,9,0,0,8,6,0,2,5] [10] [] t123868 = true := by
  decide +kernel
def t123867 : CertTree := (.conflictDup 5 7 7 10)
theorem t123867_ok : checkTreeNode 11 72 11 [1,3,0,0,8,10,6,9,2,5] [] [] t123867 = true := by
  decide +kernel
def t123866 : CertTree := (.advance 7 9 t160219)
theorem t123866_ok : checkTreeNode 11 72 11 [1,3,0,10,8,0,6,9,2,5] [] [] t123866 = true := by
  dsimp only [t123866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160219_ok]
  decide +kernel
def t123865 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t123865_ok : checkTreeNode 11 72 11 [1,3,10,0,8,0,6,9,2,5] [] [] t123865 = true := by
  decide +kernel
def t123864 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t123864_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,6,9,2,5] [10] [] t123864 = true := by
  decide +kernel
def t123863 : CertTree := (.conflictDup 4 6 7 10)
theorem t123863_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,6,10,2,5] [] [] t123863 = true := by
  decide +kernel
def t123862 : CertTree := (.branch false t160216 [(2,t160217),(7,t160218)])
theorem t123862_ok : checkTreeNode 11 72 11 [1,3,0,10,8,9,6,0,2,5] [] [] t123862 = true := by
  dsimp only [t123862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160216_ok,t160217_ok,t160218_ok]
  decide +kernel
def t123861 : CertTree := (.branch false t160213 [(3,t160214),(7,t160215)])
theorem t123861_ok : checkTreeNode 11 72 11 [1,3,10,0,8,9,6,0,2,5] [] [] t123861 = true := by
  dsimp only [t123861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160213_ok,t160214_ok,t160215_ok]
  decide +kernel
def t123860 : CertTree := (.dual 5 [(1,p 0xa92838b24318818c2),(1,p 0x1218c6)] [])
theorem t123860_ok : checkTreeNode 11 72 11 [1,3,0,0,8,9,6,0,2,5] [10] [] t123860 = true := by
  decide +kernel
def t123859 : CertTree := (.conflictDup 3 5 7 10)
theorem t123859_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,6,10,2,5] [] [] t123859 = true := by
  decide +kernel
def t123858 : CertTree := (.branch false t160210 [(2,t160211),(7,t160212)])
theorem t123858_ok : checkTreeNode 11 72 11 [1,3,0,9,8,10,6,0,2,5] [] [] t123858 = true := by
  dsimp only [t123858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160210_ok,t160211_ok,t160212_ok]
  decide +kernel
def t123857 : CertTree := (.branch false t160207 [(5,t160208),(7,t160209)])
theorem t123857_ok : checkTreeNode 11 72 11 [1,3,10,9,8,0,6,0,2,5] [] [] t123857 = true := by
  dsimp only [t123857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160207_ok,t160208_ok,t160209_ok]
  decide +kernel
def t123856 : CertTree := (.dual 6 [(1,p 0x1529071e398a24418820c2)] [])
theorem t123856_ok : checkTreeNode 11 72 11 [1,3,0,9,8,0,6,0,2,5] [10] [] t123856 = true := by
  decide +kernel
def t123855 : CertTree := (.conflictDup 1 3 7 9)
theorem t123855_ok : checkTreeNode 11 72 11 [1,3,9,0,8,0,6,10,2,5] [] [] t123855 = true := by
  decide +kernel
def t123854 : CertTree := (.branch false t160204 [(3,t160205),(7,t160206)])
theorem t123854_ok : checkTreeNode 11 72 11 [1,3,9,0,8,10,6,0,2,5] [] [] t123854 = true := by
  dsimp only [t123854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160204_ok,t160205_ok,t160206_ok]
  decide +kernel
def t123853 : CertTree := (.branch false t160201 [(5,t160202),(7,t160203)])
theorem t123853_ok : checkTreeNode 11 72 11 [1,3,9,10,8,0,6,0,2,5] [] [] t123853 = true := by
  dsimp only [t123853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160201_ok,t160202_ok,t160203_ok]
  decide +kernel
def t123852 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t123852_ok : checkTreeNode 11 72 11 [1,3,9,0,8,0,6,0,2,5] [10] [] t123852 = true := by
  decide +kernel
def t123851 : CertTree := (.conflictDup 5 7 7 10)
theorem t123851_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,6,9,2,5] [] [] t123851 = true := by
  decide +kernel
def t123850 : CertTree := (.advance 7 9 t160200)
theorem t123850_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,6,9,2,5] [] [] t123850 = true := by
  dsimp only [t123850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160200_ok]
  decide +kernel
def t123849 : CertTree := (.conflictDup 0 4 6 10)
theorem t123849_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,6,9,2,5] [] [] t123849 = true := by
  decide +kernel
def t123848 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t123848_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,6,9,2,5] [10] [] t123848 = true := by
  decide +kernel
def t123847 : CertTree := (.branch false t160197 [(2,t160198),(4,t160199)])
theorem t123847_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,6,10,2,5] [] [] t123847 = true := by
  dsimp only [t123847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160197_ok,t160198_ok,t160199_ok]
  decide +kernel
def t123846 : CertTree := (.branch false t160194 [(2,t160195),(7,t160196)])
theorem t123846_ok : checkTreeNode 11 72 11 [1,3,0,8,10,9,6,0,2,5] [] [] t123846 = true := by
  dsimp only [t123846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160194_ok,t160195_ok,t160196_ok]
  decide +kernel
def t123845 : CertTree := (.branch false t160191 [(4,t160192),(7,t160193)])
theorem t123845_ok : checkTreeNode 11 72 11 [1,3,10,8,0,9,6,0,2,5] [] [] t123845 = true := by
  dsimp only [t123845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160191_ok,t160192_ok,t160193_ok]
  decide +kernel
def t123844 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t123844_ok : checkTreeNode 11 72 11 [1,3,0,8,0,9,6,0,2,5] [10] [] t123844 = true := by
  decide +kernel
def t123843 : CertTree := (.conflictDup 3 5 7 10)
theorem t123843_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,6,10,2,5] [] [] t123843 = true := by
  decide +kernel
def t123842 : CertTree := (.branch false t160188 [(2,t160189),(7,t160190)])
theorem t123842_ok : checkTreeNode 11 72 11 [1,3,0,8,9,10,6,0,2,5] [] [] t123842 = true := by
  dsimp only [t123842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160188_ok,t160189_ok,t160190_ok]
  decide +kernel
def t123841 : CertTree := (.branch false t160185 [(5,t160186),(7,t160187)])
theorem t123841_ok : checkTreeNode 11 72 11 [1,3,10,8,9,0,6,0,2,5] [] [] t123841 = true := by
  dsimp only [t123841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160185_ok,t160186_ok,t160187_ok]
  decide +kernel
def t123840 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t123840_ok : checkTreeNode 11 72 11 [1,3,0,8,9,0,6,0,2,5] [10] [] t123840 = true := by
  decide +kernel
def t123839 : CertTree := (.conflictDup 2 4 7 10)
theorem t123839_ok : checkTreeNode 11 72 11 [1,3,9,8,0,0,6,10,2,5] [] [] t123839 = true := by
  decide +kernel
def t123838 : CertTree := (.branch false t160182 [(4,t160183),(7,t160184)])
theorem t123838_ok : checkTreeNode 11 72 11 [1,3,9,8,0,10,6,0,2,5] [] [] t123838 = true := by
  dsimp only [t123838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160182_ok,t160183_ok,t160184_ok]
  decide +kernel
def t123837 : CertTree := (.branch false t160179 [(5,t160180),(7,t160181)])
theorem t123837_ok : checkTreeNode 11 72 11 [1,3,9,8,10,0,6,0,2,5] [] [] t123837 = true := by
  dsimp only [t123837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160179_ok,t160180_ok,t160181_ok]
  decide +kernel
def t123836 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t123836_ok : checkTreeNode 11 72 11 [1,3,9,8,0,0,6,0,2,5] [10] [] t123836 = true := by
  decide +kernel
def t123835 : CertTree := (.conflictDup 0 3 7 9)
theorem t123835_ok : checkTreeNode 11 72 11 [1,3,8,0,0,9,6,10,2,5] [] [] t123835 = true := by
  decide +kernel
def t123834 : CertTree := (.advance 1 3 t160178)
theorem t123834_ok : checkTreeNode 11 72 11 [1,3,8,0,10,9,6,0,2,5] [] [] t123834 = true := by
  dsimp only [t123834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160178_ok]
  decide +kernel
def t123833 : CertTree := (.advance 1 3 t160177)
theorem t123833_ok : checkTreeNode 11 72 11 [1,3,8,10,0,9,6,0,2,5] [] [] t123833 = true := by
  dsimp only [t123833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160177_ok]
  decide +kernel
def t123832 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t123832_ok : checkTreeNode 11 72 11 [1,3,8,0,0,9,6,0,2,5] [10] [] t123832 = true := by
  decide +kernel
def t123831 : CertTree := (.conflictDup 0 3 7 9)
theorem t123831_ok : checkTreeNode 11 72 11 [1,3,8,0,9,0,6,10,2,5] [] [] t123831 = true := by
  decide +kernel
def t123830 : CertTree := (.advance 1 3 t160176)
theorem t123830_ok : checkTreeNode 11 72 11 [1,3,8,0,9,10,6,0,2,5] [] [] t123830 = true := by
  dsimp only [t123830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160176_ok]
  decide +kernel
def t123829 : CertTree := (.advance 1 3 t160175)
theorem t123829_ok : checkTreeNode 11 72 11 [1,3,8,10,9,0,6,0,2,5] [] [] t123829 = true := by
  dsimp only [t123829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160175_ok]
  decide +kernel
def t123828 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t123828_ok : checkTreeNode 11 72 11 [1,3,8,0,9,0,6,0,2,5] [10] [] t123828 = true := by
  decide +kernel
def t123827 : CertTree := (.conflictDup 2 4 7 10)
theorem t123827_ok : checkTreeNode 11 72 11 [1,3,8,9,0,0,6,10,2,5] [] [] t123827 = true := by
  decide +kernel
def t123826 : CertTree := (.advance 1 3 t160174)
theorem t123826_ok : checkTreeNode 11 72 11 [1,3,8,9,0,10,6,0,2,5] [] [] t123826 = true := by
  dsimp only [t123826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160174_ok]
  decide +kernel
def t123825 : CertTree := (.advance 1 3 t160173)
theorem t123825_ok : checkTreeNode 11 72 11 [1,3,8,9,10,0,6,0,2,5] [] [] t123825 = true := by
  dsimp only [t123825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160173_ok]
  decide +kernel
def t123824 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t123824_ok : checkTreeNode 11 72 11 [1,3,8,9,0,0,6,0,2,5] [10] [] t123824 = true := by
  decide +kernel
def t85242 : CertTree := (.advance 8 10 t124068)
theorem t85242_ok : checkTreeNode 11 72 10 [1,4,0,3,6,0,7,0,2,8] [] [] t85242 = true := by
  dsimp only [t85242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124068_ok]
  decide +kernel
def t85241 : CertTree := (.advance 8 10 t124067)
theorem t85241_ok : checkTreeNode 11 72 10 [1,4,0,3,6,7,0,0,2,8] [] [] t85241 = true := by
  dsimp only [t85241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124067_ok]
  decide +kernel
def t84990 : CertTree := (.conflictDup 5 7 7 10)
theorem t84990_ok : checkTreeNode 11 72 10 [1,3,0,0,0,9,6,8,2,5] [] [] t84990 = true := by
  decide +kernel
def t84989 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t84989_ok : checkTreeNode 11 72 10 [1,3,0,0,9,0,6,8,2,5] [] [] t84989 = true := by
  decide +kernel
def t84988 : CertTree := (.advance 7 9 t123884)
theorem t84988_ok : checkTreeNode 11 72 10 [1,3,0,9,0,0,6,8,2,5] [] [] t84988 = true := by
  dsimp only [t84988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123884_ok]
  decide +kernel
def t84987 : CertTree := (.dual 9 [(1,p 0x89e58841842082102),(2,p 0x7962108)] [])
theorem t84987_ok : checkTreeNode 11 72 10 [1,3,9,0,0,0,6,8,2,5] [] [] t84987 = true := by
  decide +kernel
def t84986 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t84986_ok : checkTreeNode 11 72 10 [1,3,0,0,0,0,6,8,2,5] [9] [] t84986 = true := by
  decide +kernel
def t84985 : CertTree := (.branch false t123880 [(2,t123881),(3,t123882),(4,t123883)])
theorem t84985_ok : checkTreeNode 11 72 10 [1,3,0,0,0,8,6,9,2,5] [] [] t84985 = true := by
  dsimp only [t84985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123880_ok,t123881_ok,t123882_ok,t123883_ok]
  decide +kernel
def t84984 : CertTree := (.branch false t123876 [(2,t123877),(3,t123878),(7,t123879)])
theorem t84984_ok : checkTreeNode 11 72 10 [1,3,0,0,9,8,6,0,2,5] [] [] t84984 = true := by
  dsimp only [t84984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123876_ok,t123877_ok,t123878_ok,t123879_ok]
  decide +kernel
def t84983 : CertTree := (.branch false t123872 [(2,t123873),(4,t123874),(7,t123875)])
theorem t84983_ok : checkTreeNode 11 72 10 [1,3,0,9,0,8,6,0,2,5] [] [] t84983 = true := by
  dsimp only [t84983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123872_ok,t123873_ok,t123874_ok,t123875_ok]
  decide +kernel
def t84982 : CertTree := (.branch false t123868 [(3,t123869),(4,t123870),(7,t123871)])
theorem t84982_ok : checkTreeNode 11 72 10 [1,3,9,0,0,8,6,0,2,5] [] [] t84982 = true := by
  dsimp only [t84982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123868_ok,t123869_ok,t123870_ok,t123871_ok]
  decide +kernel
def t84981 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t84981_ok : checkTreeNode 11 72 10 [1,3,0,0,0,8,6,0,2,5] [9] [] t84981 = true := by
  decide +kernel
def t84980 : CertTree := (.branch false t123864 [(2,t123865),(3,t123866),(5,t123867)])
theorem t84980_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,6,9,2,5] [] [] t84980 = true := by
  dsimp only [t84980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123864_ok,t123865_ok,t123866_ok,t123867_ok]
  decide +kernel
def t84979 : CertTree := (.branch false t123860 [(2,t123861),(3,t123862),(7,t123863)])
theorem t84979_ok : checkTreeNode 11 72 10 [1,3,0,0,8,9,6,0,2,5] [] [] t84979 = true := by
  dsimp only [t84979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123860_ok,t123861_ok,t123862_ok,t123863_ok]
  decide +kernel
def t84978 : CertTree := (.branch false t123856 [(2,t123857),(5,t123858),(7,t123859)])
theorem t84978_ok : checkTreeNode 11 72 10 [1,3,0,9,8,0,6,0,2,5] [] [] t84978 = true := by
  dsimp only [t84978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123856_ok,t123857_ok,t123858_ok,t123859_ok]
  decide +kernel
def t84977 : CertTree := (.branch false t123852 [(3,t123853),(5,t123854),(7,t123855)])
theorem t84977_ok : checkTreeNode 11 72 10 [1,3,9,0,8,0,6,0,2,5] [] [] t84977 = true := by
  dsimp only [t84977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123852_ok,t123853_ok,t123854_ok,t123855_ok]
  decide +kernel
def t84976 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b24318818c2),(3333,p 0x18c61218c6)] [])
theorem t84976_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,6,0,2,5] [9] [] t84976 = true := by
  decide +kernel
def t84975 : CertTree := (.branch false t123848 [(2,t123849),(4,t123850),(5,t123851)])
theorem t84975_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,6,9,2,5] [] [] t84975 = true := by
  dsimp only [t84975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123848_ok,t123849_ok,t123850_ok,t123851_ok]
  decide +kernel
def t84974 : CertTree := (.branch false t123844 [(2,t123845),(4,t123846),(7,t123847)])
theorem t84974_ok : checkTreeNode 11 72 10 [1,3,0,8,0,9,6,0,2,5] [] [] t84974 = true := by
  dsimp only [t84974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123844_ok,t123845_ok,t123846_ok,t123847_ok]
  decide +kernel
def t84973 : CertTree := (.branch false t123840 [(2,t123841),(5,t123842),(7,t123843)])
theorem t84973_ok : checkTreeNode 11 72 10 [1,3,0,8,9,0,6,0,2,5] [] [] t84973 = true := by
  dsimp only [t84973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123840_ok,t123841_ok,t123842_ok,t123843_ok]
  decide +kernel
def t84972 : CertTree := (.branch false t123836 [(4,t123837),(5,t123838),(7,t123839)])
theorem t84972_ok : checkTreeNode 11 72 10 [1,3,9,8,0,0,6,0,2,5] [] [] t84972 = true := by
  dsimp only [t84972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123836_ok,t123837_ok,t123838_ok,t123839_ok]
  decide +kernel
def t84971 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t84971_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,6,0,2,5] [9] [] t84971 = true := by
  decide +kernel
def t84970 : CertTree := (.conflictDup 1 3 7 9)
theorem t84970_ok : checkTreeNode 11 72 10 [1,3,8,0,0,0,6,9,2,5] [] [] t84970 = true := by
  decide +kernel
def t84969 : CertTree := (.branch false t123832 [(3,t123833),(4,t123834),(7,t123835)])
theorem t84969_ok : checkTreeNode 11 72 10 [1,3,8,0,0,9,6,0,2,5] [] [] t84969 = true := by
  dsimp only [t84969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123832_ok,t123833_ok,t123834_ok,t123835_ok]
  decide +kernel
def t84968 : CertTree := (.branch false t123828 [(3,t123829),(5,t123830),(7,t123831)])
theorem t84968_ok : checkTreeNode 11 72 10 [1,3,8,0,9,0,6,0,2,5] [] [] t84968 = true := by
  dsimp only [t84968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123828_ok,t123829_ok,t123830_ok,t123831_ok]
  decide +kernel
def t84967 : CertTree := (.branch false t123824 [(4,t123825),(5,t123826),(7,t123827)])
theorem t84967_ok : checkTreeNode 11 72 10 [1,3,8,9,0,0,6,0,2,5] [] [] t84967 = true := by
  dsimp only [t84967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123824_ok,t123825_ok,t123826_ok,t123827_ok]
  decide +kernel
def t84966 : CertTree := (.dual 9 [(1,p 0x54a41c89e58841842082102),(2,p 0x84207962108)] [])
theorem t84966_ok : checkTreeNode 11 72 10 [1,3,8,0,0,0,6,0,2,5] [9] [] t84966 = true := by
  decide +kernel
def t50980 : CertTree := (.advance 3 5 t85242)
theorem t50980_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,7,0,2,8] [] [] t50980 = true := by
  dsimp only [t50980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85242_ok]
  decide +kernel
def t50979 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e4c731439882c518820c2),(666,p 0xa94a48a520528e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t50979_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,7,8,2,0] [] [] t50979 = true := by
  decide +kernel
def t50978 : CertTree := (.dual 10003 [(270,p 0xa94a49529071483094144a083c618830c2),(271,p 0xa94a49529071483094144a0834618830c2),(270,p 0xa94a4952907128309414420834618830c2),(6216,p 0x5294)] [])
theorem t50978_ok : checkTreeNode 11 72 9 [1,4,0,3,6,8,7,0,2,0] [] [] t50978 = true := by
  decide +kernel
def t50977 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50977_ok : checkTreeNode 11 72 9 [1,4,8,3,6,0,7,0,2,0] [] [] t50977 = true := by
  decide +kernel
def t50976 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50976_ok : checkTreeNode 11 72 9 [1,4,0,3,6,0,7,0,2,0] [8] [] t50976 = true := by
  decide +kernel
def t50975 : CertTree := (.advance 3 5 t85241)
theorem t50975_ok : checkTreeNode 11 72 9 [1,4,0,3,6,7,0,0,2,8] [] [] t50975 = true := by
  dsimp only [t50975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85241_ok]
  decide +kernel
def t50974 : CertTree := (.dual 10003 [(556,p 0xa94a48a520a94730939441c834618830c2),(555,p 0x2a529229482641cc24418820c2),(5556,p 0x5294)] [])
theorem t50974_ok : checkTreeNode 11 72 9 [1,4,0,3,6,7,0,8,2,0] [] [] t50974 = true := by
  decide +kernel
def t50973 : CertTree := (.dual 10003 [(270,p 0xa94a49529071483094144a083c618830c2),(271,p 0xa94a49529071483094144a0834618830c2),(270,p 0xa94a4952907128309414420834618830c2),(6216,p 0x5294)] [])
theorem t50973_ok : checkTreeNode 11 72 9 [1,4,0,3,6,7,8,0,2,0] [] [] t50973 = true := by
  decide +kernel
def t50972 : CertTree := (.conflictDup 0 3 4 6)
theorem t50972_ok : checkTreeNode 11 72 9 [1,4,8,3,6,7,0,0,2,0] [] [] t50972 = true := by
  decide +kernel
def t50971 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t50971_ok : checkTreeNode 11 72 9 [1,4,0,3,6,7,0,0,2,0] [8] [] t50971 = true := by
  decide +kernel
def t50788 : CertTree := (.branch false t84986 [(2,t84987),(3,t84988),(4,t84989),(5,t84990)])
theorem t50788_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,6,8,2,5] [] [] t50788 = true := by
  dsimp only [t50788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84986_ok,t84987_ok,t84988_ok,t84989_ok,t84990_ok]
  decide +kernel
def t50787 : CertTree := (.branch false t84981 [(2,t84982),(3,t84983),(4,t84984),(7,t84985)])
theorem t50787_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,6,0,2,5] [] [] t50787 = true := by
  dsimp only [t50787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84981_ok,t84982_ok,t84983_ok,t84984_ok,t84985_ok]
  decide +kernel
def t50786 : CertTree := (.branch false t84976 [(2,t84977),(3,t84978),(5,t84979),(7,t84980)])
theorem t50786_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,6,0,2,5] [] [] t50786 = true := by
  dsimp only [t50786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84976_ok,t84977_ok,t84978_ok,t84979_ok,t84980_ok]
  decide +kernel
def t50785 : CertTree := (.branch false t84971 [(2,t84972),(4,t84973),(5,t84974),(7,t84975)])
theorem t50785_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,6,0,2,5] [] [] t50785 = true := by
  dsimp only [t50785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84971_ok,t84972_ok,t84973_ok,t84974_ok,t84975_ok]
  decide +kernel
def t50784 : CertTree := (.branch false t84966 [(3,t84967),(4,t84968),(5,t84969),(7,t84970)])
theorem t50784_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,6,0,2,5] [] [] t50784 = true := by
  dsimp only [t50784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84966_ok,t84967_ok,t84968_ok,t84969_ok,t84970_ok]
  decide +kernel
def t50783 : CertTree := (.dual 7 [(1,p 0xa9483913cd2c418820c2)] [])
theorem t50783_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,6,0,2,5] [8] [] t50783 = true := by
  decide +kernel
def t26134 : CertTree := (.conflictDup 3 5 8 10)
theorem t26134_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,0,2,7] [] [] t26134 = true := by
  decide +kernel
def t26133 : CertTree := (.conflictDup 3 5 7 9)
theorem t26133_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,7,2,0] [] [] t26133 = true := by
  decide +kernel
def t26132 : CertTree := (.branch false t50976 [(2,t50977),(5,t50978),(7,t50979),(9,t50980)])
theorem t26132_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,7,0,2,0] [] [] t26132 = true := by
  dsimp only [t26132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50976_ok,t50977_ok,t50978_ok,t50979_ok,t50980_ok]
  decide +kernel
def t26131 : CertTree := (.branch false t50971 [(2,t50972),(6,t50973),(7,t50974),(9,t50975)])
theorem t26131_ok : checkTreeNode 11 72 8 [1,4,0,3,6,7,0,0,2,0] [] [] t26131 = true := by
  dsimp only [t26131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50971_ok,t50972_ok,t50973_ok,t50974_ok,t50975_ok]
  decide +kernel
def t26130 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t26130_ok : checkTreeNode 11 72 8 [1,4,7,3,6,0,0,0,2,0] [] [] t26130 = true := by
  decide +kernel
def t26129 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t26129_ok : checkTreeNode 11 72 8 [1,4,0,3,6,0,0,0,2,0] [7] [] t26129 = true := by
  decide +kernel
def t26001 : CertTree := (.branch false t50783 [(2,t50784),(3,t50785),(4,t50786),(5,t50787),(7,t50788)])
theorem t26001_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,6,0,2,5] [] [] t26001 = true := by
  dsimp only [t26001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50783_ok,t50784_ok,t50785_ok,t50786_ok,t50787_ok,t50788_ok]
  decide +kernel
def t10647 : CertTree := (.branch false t26129 [(2,t26130),(5,t26131),(6,t26132),(7,t26133),(9,t26134)])
theorem t10647_ok : checkTreeNode 11 72 7 [1,4,0,3,6,0,0,0,2,0] [] [] t10647 = true := by
  dsimp only [t10647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26129_ok,t26130_ok,t26131_ok,t26132_ok,t26133_ok,t26134_ok]
  decide +kernel
def t10646 : CertTree := (.dual 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] [])
theorem t10646_ok : checkTreeNode 11 72 7 [1,4,6,3,0,0,0,0,2,0] [] [] t10646 = true := by
  decide +kernel
def t10645 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t10645_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,0,2,0] [6] [] t10645 = true := by
  decide +kernel
def t10546 : CertTree := (.dual 4 [(1,p 0x44d2c91c318818c2),(1,p 0x79a59218c6),(1,p 0x1e6962108),(1,p 0x6962108)] [])
theorem t10546_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,6,2,5] [] [] t10546 = true := by
  decide +kernel
def t10545 : CertTree := (.advance 8 10 t26001)
theorem t10545_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,6,0,2,5] [] [] t10545 = true := by
  dsimp only [t10545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26001_ok]
  decide +kernel
end Pure11L72
