import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t169724 : CertTree := (.conflictDup 1 3 8 10)
theorem t169724_ok : checkTreeNode 11 72 12 [2,1,11,4,9,10,6,8,7,5] [] [] t169724 = true := by
  decide +kernel
def t169723 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t169723_ok : checkTreeNode 11 72 12 [2,1,0,4,9,10,6,8,7,5] [11] [] t169723 = true := by
  decide +kernel
def t169722 : CertTree := (.conflictDup 1 3 8 10)
theorem t169722_ok : checkTreeNode 11 72 12 [2,1,11,4,9,6,8,10,7,5] [] [] t169722 = true := by
  decide +kernel
def t169721 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t169721_ok : checkTreeNode 11 72 12 [2,1,0,4,9,6,8,10,7,5] [11] [] t169721 = true := by
  decide +kernel
def t169720 : CertTree := (.conflictDup 2 4 8 10)
theorem t169720_ok : checkTreeNode 11 72 12 [2,1,11,4,8,6,7,9,10,5] [] [] t169720 = true := by
  decide +kernel
def t169719 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t169719_ok : checkTreeNode 11 72 12 [2,1,0,4,8,6,7,9,10,5] [11] [] t169719 = true := by
  decide +kernel
def t133100 : CertTree := (.conflictDup 3 5 6 8)
theorem t133100_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,8,6,7,5] [] [] t133100 = true := by
  decide +kernel
def t133099 : CertTree := (.conflictDup 0 3 7 9)
theorem t133099_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,8,6,7,5] [] [] t133099 = true := by
  decide +kernel
def t133098 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133098_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,8,6,7,5] [10] [] t133098 = true := by
  decide +kernel
def t133097 : CertTree := (.conflictDup 4 6 7 10)
theorem t133097_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,9,6,7,5] [] [] t133097 = true := by
  decide +kernel
def t133096 : CertTree := (.conflictDup 0 3 7 9)
theorem t133096_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,9,6,7,5] [] [] t133096 = true := by
  decide +kernel
def t133095 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133095_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,9,6,7,5] [10] [] t133095 = true := by
  decide +kernel
def t133094 : CertTree := (.conflictDup 3 6 6 9)
theorem t133094_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,7,6,9,5] [] [] t133094 = true := by
  decide +kernel
def t133093 : CertTree := (.conflictDup 2 4 8 10)
theorem t133093_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,7,6,9,5] [] [] t133093 = true := by
  decide +kernel
def t133092 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133092_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,7,6,9,5] [10] [] t133092 = true := by
  decide +kernel
def t133091 : CertTree := (.conflictDup 3 6 7 10)
theorem t133091_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,7,6,10,5] [] [] t133091 = true := by
  decide +kernel
def t133090 : CertTree := (.conflictDup 0 3 6 8)
theorem t133090_ok : checkTreeNode 11 72 11 [2,1,10,4,8,9,7,6,0,5] [] [] t133090 = true := by
  decide +kernel
def t133089 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133089_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,7,6,0,5] [10] [] t133089 = true := by
  decide +kernel
def t133088 : CertTree := (.conflictDup 3 5 7 9)
theorem t133088_ok : checkTreeNode 11 72 11 [2,1,0,4,10,7,9,6,8,5] [] [] t133088 = true := by
  decide +kernel
def t133087 : CertTree := (.conflictDup 0 3 8 10)
theorem t133087_ok : checkTreeNode 11 72 11 [2,1,10,4,0,7,9,6,8,5] [] [] t133087 = true := by
  decide +kernel
def t133086 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133086_ok : checkTreeNode 11 72 11 [2,1,0,4,0,7,9,6,8,5] [10] [] t133086 = true := by
  decide +kernel
def t133085 : CertTree := (.conflictDup 5 7 8 10)
theorem t133085_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,8,6,10,5] [] [] t133085 = true := by
  decide +kernel
def t133084 : CertTree := (.conflictDup 2 4 6 8)
theorem t133084_ok : checkTreeNode 11 72 11 [2,1,10,4,9,7,8,6,0,5] [] [] t133084 = true := by
  decide +kernel
def t133083 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133083_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,8,6,0,5] [10] [] t133083 = true := by
  decide +kernel
def t133082 : CertTree := (.conflictDup 5 7 7 10)
theorem t133082_ok : checkTreeNode 11 72 11 [2,1,0,4,7,10,9,6,8,5] [] [] t133082 = true := by
  decide +kernel
def t133081 : CertTree := (.conflictDup 0 3 8 10)
theorem t133081_ok : checkTreeNode 11 72 11 [2,1,10,4,7,0,9,6,8,5] [] [] t133081 = true := by
  decide +kernel
def t133080 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133080_ok : checkTreeNode 11 72 11 [2,1,0,4,7,0,9,6,8,5] [10] [] t133080 = true := by
  decide +kernel
def t133079 : CertTree := (.conflictDup 5 7 7 10)
theorem t133079_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,10,6,8,5] [] [] t133079 = true := by
  decide +kernel
def t133078 : CertTree := (.conflictDup 0 3 8 10)
theorem t133078_ok : checkTreeNode 11 72 11 [2,1,10,4,7,9,0,6,8,5] [] [] t133078 = true := by
  decide +kernel
def t133077 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133077_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,0,6,8,5] [10] [] t133077 = true := by
  decide +kernel
def t133076 : CertTree := (.conflictDup 4 6 7 9)
theorem t133076_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,8,6,10,5] [] [] t133076 = true := by
  decide +kernel
def t133075 : CertTree := (.conflictDup 2 4 6 8)
theorem t133075_ok : checkTreeNode 11 72 11 [2,1,10,4,7,9,8,6,0,5] [] [] t133075 = true := by
  decide +kernel
def t133074 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133074_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,8,6,0,5] [10] [] t133074 = true := by
  decide +kernel
def t133073 : CertTree := (.branch false t169723 [(2,t169724)])
theorem t133073_ok : checkTreeNode 11 72 11 [2,1,0,4,9,10,6,8,7,5] [] [] t133073 = true := by
  dsimp only [t133073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169723_ok,t169724_ok]
  decide +kernel
def t133072 : CertTree := (.conflictDup 1 4 7 9)
theorem t133072_ok : checkTreeNode 11 72 11 [2,1,10,4,9,0,6,8,7,5] [] [] t133072 = true := by
  decide +kernel
def t133071 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133071_ok : checkTreeNode 11 72 11 [2,1,0,4,9,0,6,8,7,5] [10] [] t133071 = true := by
  decide +kernel
def t133070 : CertTree := (.conflictDup 3 6 6 9)
theorem t133070_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,6,9,7,5] [] [] t133070 = true := by
  decide +kernel
def t133069 : CertTree := (.conflictDup 1 4 6 8)
theorem t133069_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,6,9,7,5] [] [] t133069 = true := by
  decide +kernel
def t133068 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133068_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,6,9,7,5] [10] [] t133068 = true := by
  decide +kernel
def t133067 : CertTree := (.conflictDup 4 6 7 9)
theorem t133067_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,6,10,7,5] [] [] t133067 = true := by
  decide +kernel
def t133066 : CertTree := (.conflictDup 2 4 5 7)
theorem t133066_ok : checkTreeNode 11 72 11 [2,1,10,4,9,8,6,0,7,5] [] [] t133066 = true := by
  decide +kernel
def t133065 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133065_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,6,0,7,5] [10] [] t133065 = true := by
  decide +kernel
def t133064 : CertTree := (.conflictDup 5 7 7 9)
theorem t133064_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,6,7,9,5] [] [] t133064 = true := by
  decide +kernel
def t133063 : CertTree := (.conflictDup 2 4 8 10)
theorem t133063_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,6,7,9,5] [] [] t133063 = true := by
  decide +kernel
def t133062 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133062_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,6,7,9,5] [10] [] t133062 = true := by
  decide +kernel
def t133061 : CertTree := (.conflictDup 5 7 8 10)
theorem t133061_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,6,7,10,5] [] [] t133061 = true := by
  decide +kernel
def t133060 : CertTree := (.conflictDup 0 3 6 8)
theorem t133060_ok : checkTreeNode 11 72 11 [2,1,10,4,8,9,6,7,0,5] [] [] t133060 = true := by
  decide +kernel
def t133059 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133059_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,6,7,0,5] [10] [] t133059 = true := by
  decide +kernel
def t133058 : CertTree := (.conflictDup 3 6 7 9)
theorem t133058_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,6,10,9,5] [] [] t133058 = true := by
  decide +kernel
def t133057 : CertTree := (.conflictDup 2 4 8 10)
theorem t133057_ok : checkTreeNode 11 72 11 [2,1,10,4,8,7,6,0,9,5] [] [] t133057 = true := by
  decide +kernel
def t133056 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133056_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,6,0,9,5] [10] [] t133056 = true := by
  decide +kernel
def t133055 : CertTree := (.conflictDup 4 6 7 9)
theorem t133055_ok : checkTreeNode 11 72 11 [2,1,0,4,7,10,6,9,8,5] [] [] t133055 = true := by
  decide +kernel
def t133054 : CertTree := (.conflictDup 0 3 8 10)
theorem t133054_ok : checkTreeNode 11 72 11 [2,1,10,4,7,0,6,9,8,5] [] [] t133054 = true := by
  decide +kernel
def t133053 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133053_ok : checkTreeNode 11 72 11 [2,1,0,4,7,0,6,9,8,5] [10] [] t133053 = true := by
  decide +kernel
def t133052 : CertTree := (.conflictDup 4 6 6 8)
theorem t133052_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,6,10,8,5] [] [] t133052 = true := by
  decide +kernel
def t133051 : CertTree := (.conflictDup 0 3 8 10)
theorem t133051_ok : checkTreeNode 11 72 11 [2,1,10,4,7,9,6,0,8,5] [] [] t133051 = true := by
  decide +kernel
def t133050 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133050_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,6,0,8,5] [10] [] t133050 = true := by
  decide +kernel
def t133049 : CertTree := (.conflictDup 5 7 8 10)
theorem t133049_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,6,8,10,5] [] [] t133049 = true := by
  decide +kernel
def t133048 : CertTree := (.conflictDup 2 4 6 8)
theorem t133048_ok : checkTreeNode 11 72 11 [2,1,10,4,7,9,6,8,0,5] [] [] t133048 = true := by
  decide +kernel
def t133047 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133047_ok : checkTreeNode 11 72 11 [2,1,0,4,7,9,6,8,0,5] [10] [] t133047 = true := by
  decide +kernel
def t133046 : CertTree := (.conflictDup 4 6 7 9)
theorem t133046_ok : checkTreeNode 11 72 11 [2,1,0,4,10,6,8,9,7,5] [] [] t133046 = true := by
  decide +kernel
def t133045 : CertTree := (.conflictDup 0 4 6 8)
theorem t133045_ok : checkTreeNode 11 72 11 [2,1,10,4,0,6,8,9,7,5] [] [] t133045 = true := by
  decide +kernel
def t133044 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133044_ok : checkTreeNode 11 72 11 [2,1,0,4,0,6,8,9,7,5] [10] [] t133044 = true := by
  decide +kernel
def t133043 : CertTree := (.branch false t169721 [(2,t169722)])
theorem t133043_ok : checkTreeNode 11 72 11 [2,1,0,4,9,6,8,10,7,5] [] [] t133043 = true := by
  dsimp only [t133043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169721_ok,t169722_ok]
  decide +kernel
def t133042 : CertTree := (.conflictDup 2 4 5 7)
theorem t133042_ok : checkTreeNode 11 72 11 [2,1,10,4,9,6,8,0,7,5] [] [] t133042 = true := by
  decide +kernel
def t133041 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133041_ok : checkTreeNode 11 72 11 [2,1,0,4,9,6,8,0,7,5] [10] [] t133041 = true := by
  decide +kernel
def t133040 : CertTree := (.conflictDup 5 7 8 10)
theorem t133040_ok : checkTreeNode 11 72 11 [2,1,0,4,8,6,9,7,10,5] [] [] t133040 = true := by
  decide +kernel
def t133039 : CertTree := (.conflictDup 2 5 5 8)
theorem t133039_ok : checkTreeNode 11 72 11 [2,1,10,4,8,6,9,7,0,5] [] [] t133039 = true := by
  decide +kernel
def t133038 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133038_ok : checkTreeNode 11 72 11 [2,1,0,4,8,6,9,7,0,5] [10] [] t133038 = true := by
  decide +kernel
def t133037 : CertTree := (.conflictDup 3 5 8 10)
theorem t133037_ok : checkTreeNode 11 72 11 [2,1,0,4,10,6,7,8,9,5] [] [] t133037 = true := by
  decide +kernel
def t133036 : CertTree := (.conflictDup 2 4 8 10)
theorem t133036_ok : checkTreeNode 11 72 11 [2,1,10,4,0,6,7,8,9,5] [] [] t133036 = true := by
  decide +kernel
def t133035 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133035_ok : checkTreeNode 11 72 11 [2,1,0,4,0,6,7,8,9,5] [10] [] t133035 = true := by
  decide +kernel
def t133034 : CertTree := (.branch false t169719 [(2,t169720)])
theorem t133034_ok : checkTreeNode 11 72 11 [2,1,0,4,8,6,7,9,10,5] [] [] t133034 = true := by
  dsimp only [t133034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169719_ok,t169720_ok]
  decide +kernel
def t133033 : CertTree := (.conflictDup 2 5 5 8)
theorem t133033_ok : checkTreeNode 11 72 11 [2,1,10,4,8,6,7,9,0,5] [] [] t133033 = true := by
  decide +kernel
def t133032 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133032_ok : checkTreeNode 11 72 11 [2,1,0,4,8,6,7,9,0,5] [10] [] t133032 = true := by
  decide +kernel
def t93482 : CertTree := (.branch false t133098 [(2,t133099),(4,t133100)])
theorem t93482_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,8,6,7,5] [] [] t93482 = true := by
  dsimp only [t93482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133098_ok,t133099_ok,t133100_ok]
  decide +kernel
def t93481 : CertTree := (.conflictDup 3 5 7 9)
theorem t93481_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,8,6,7,5] [] [] t93481 = true := by
  decide +kernel
def t93480 : CertTree := (.conflictDup 0 3 8 10)
theorem t93480_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,8,6,7,5] [] [] t93480 = true := by
  decide +kernel
def t93479 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93479_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,8,6,7,5] [9] [] t93479 = true := by
  decide +kernel
def t93478 : CertTree := (.branch false t133095 [(2,t133096),(4,t133097)])
theorem t93478_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,9,6,7,5] [] [] t93478 = true := by
  dsimp only [t93478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133095_ok,t133096_ok,t133097_ok]
  decide +kernel
def t93477 : CertTree := (.conflictDup 3 5 7 9)
theorem t93477_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,0,6,7,5] [] [] t93477 = true := by
  decide +kernel
def t93476 : CertTree := (.conflictDup 0 3 8 10)
theorem t93476_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,0,6,7,5] [] [] t93476 = true := by
  decide +kernel
def t93475 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93475_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,0,6,7,5] [9] [] t93475 = true := by
  decide +kernel
def t93474 : CertTree := (.conflictDup 5 7 7 9)
theorem t93474_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,7,6,9,5] [] [] t93474 = true := by
  decide +kernel
def t93473 : CertTree := (.conflictDup 3 5 6 8)
theorem t93473_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,7,6,0,5] [] [] t93473 = true := by
  decide +kernel
def t93472 : CertTree := (.conflictDup 2 4 6 8)
theorem t93472_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,7,6,0,5] [] [] t93472 = true := by
  decide +kernel
def t93471 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93471_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,7,6,0,5] [9] [] t93471 = true := by
  decide +kernel
def t93470 : CertTree := (.branch false t133092 [(2,t133093),(5,t133094)])
theorem t93470_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,7,6,9,5] [] [] t93470 = true := by
  dsimp only [t93470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133092_ok,t133093_ok,t133094_ok]
  decide +kernel
def t93469 : CertTree := (.branch false t133089 [(2,t133090),(8,t133091)])
theorem t93469_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,7,6,0,5] [] [] t93469 = true := by
  dsimp only [t93469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133089_ok,t133090_ok,t133091_ok]
  decide +kernel
def t93468 : CertTree := (.conflictDup 2 4 6 8)
theorem t93468_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,7,6,0,5] [] [] t93468 = true := by
  decide +kernel
def t93467 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93467_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,7,6,0,5] [9] [] t93467 = true := by
  decide +kernel
def t93466 : CertTree := (.branch false t133086 [(2,t133087),(4,t133088)])
theorem t93466_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,9,6,8,5] [] [] t93466 = true := by
  dsimp only [t93466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133086_ok,t133087_ok,t133088_ok]
  decide +kernel
def t93465 : CertTree := (.conflictDup 3 5 8 10)
theorem t93465_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,0,6,8,5] [] [] t93465 = true := by
  decide +kernel
def t93464 : CertTree := (.conflictDup 2 4 8 10)
theorem t93464_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,0,6,8,5] [] [] t93464 = true := by
  decide +kernel
def t93463 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93463_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,0,6,8,5] [9] [] t93463 = true := by
  decide +kernel
def t93462 : CertTree := (.conflictDup 6 8 8 10)
theorem t93462_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,8,6,9,5] [] [] t93462 = true := by
  decide +kernel
def t93461 : CertTree := (.branch false t133083 [(2,t133084),(8,t133085)])
theorem t93461_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,8,6,0,5] [] [] t93461 = true := by
  dsimp only [t93461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133083_ok,t133084_ok,t133085_ok]
  decide +kernel
def t93460 : CertTree := (.conflictDup 1 4 6 8)
theorem t93460_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,8,6,0,5] [] [] t93460 = true := by
  decide +kernel
def t93459 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93459_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,8,6,0,5] [9] [] t93459 = true := by
  decide +kernel
def t93458 : CertTree := (.conflictDup 4 6 7 9)
theorem t93458_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,6,9,5] [] [] t93458 = true := by
  decide +kernel
def t93457 : CertTree := (.conflictDup 4 6 6 8)
theorem t93457_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,9,6,0,5] [] [] t93457 = true := by
  decide +kernel
def t93456 : CertTree := (.conflictDup 0 3 3 5)
theorem t93456_ok : checkTreeNode 11 72 10 [2,1,9,4,8,7,0,6,0,5] [] [] t93456 = true := by
  decide +kernel
def t93455 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93455_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,6,0,5] [9] [] t93455 = true := by
  decide +kernel
def t93454 : CertTree := (.branch false t133080 [(2,t133081),(5,t133082)])
theorem t93454_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,9,6,8,5] [] [] t93454 = true := by
  dsimp only [t93454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133080_ok,t133081_ok,t133082_ok]
  decide +kernel
def t93453 : CertTree := (.branch false t133077 [(2,t133078),(6,t133079)])
theorem t93453_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,0,6,8,5] [] [] t93453 = true := by
  dsimp only [t93453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133077_ok,t133078_ok,t133079_ok]
  decide +kernel
def t93452 : CertTree := (.conflictDup 2 4 8 10)
theorem t93452_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,0,6,8,5] [] [] t93452 = true := by
  decide +kernel
def t93451 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93451_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,0,6,8,5] [9] [] t93451 = true := by
  decide +kernel
def t93450 : CertTree := (.conflictDup 6 8 8 10)
theorem t93450_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,8,6,9,5] [] [] t93450 = true := by
  decide +kernel
def t93449 : CertTree := (.branch false t133074 [(2,t133075),(8,t133076)])
theorem t93449_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,8,6,0,5] [] [] t93449 = true := by
  dsimp only [t93449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133074_ok,t133075_ok,t133076_ok]
  decide +kernel
def t93448 : CertTree := (.conflictDup 1 4 6 8)
theorem t93448_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,8,6,0,5] [] [] t93448 = true := by
  decide +kernel
def t93447 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93447_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,8,6,0,5] [9] [] t93447 = true := by
  decide +kernel
def t93446 : CertTree := (.conflictDup 4 6 7 9)
theorem t93446_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,0,6,9,5] [] [] t93446 = true := by
  decide +kernel
def t93445 : CertTree := (.conflictDup 4 6 6 8)
theorem t93445_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,9,6,0,5] [] [] t93445 = true := by
  decide +kernel
def t93444 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t93444_ok : checkTreeNode 11 72 10 [2,1,9,4,7,8,0,6,0,5] [] [] t93444 = true := by
  decide +kernel
def t93443 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93443_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,0,6,0,5] [9] [] t93443 = true := by
  decide +kernel
def t93442 : CertTree := (.conflictDup 5 7 7 9)
theorem t93442_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,6,8,7,5] [] [] t93442 = true := by
  decide +kernel
def t93441 : CertTree := (.branch false t133071 [(2,t133072),(5,t133073)])
theorem t93441_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,6,8,7,5] [] [] t93441 = true := by
  dsimp only [t93441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133071_ok,t133072_ok,t133073_ok]
  decide +kernel
def t93440 : CertTree := (.conflictDup 0 3 8 10)
theorem t93440_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,6,8,7,5] [] [] t93440 = true := by
  decide +kernel
def t93439 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93439_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,6,8,7,5] [9] [] t93439 = true := by
  decide +kernel
def t93438 : CertTree := (.branch false t133068 [(2,t133069),(4,t133070)])
theorem t93438_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,6,9,7,5] [] [] t93438 = true := by
  dsimp only [t93438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133068_ok,t133069_ok,t133070_ok]
  decide +kernel
def t93437 : CertTree := (.branch false t133065 [(2,t133066),(7,t133067)])
theorem t93437_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,6,0,7,5] [] [] t93437 = true := by
  dsimp only [t93437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133065_ok,t133066_ok,t133067_ok]
  decide +kernel
def t93436 : CertTree := (.conflictDup 0 3 8 10)
theorem t93436_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,6,0,7,5] [] [] t93436 = true := by
  decide +kernel
def t93435 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t93435_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,6,0,7,5] [9] [] t93435 = true := by
  decide +kernel
def t93434 : CertTree := (.conflictDup 5 7 8 10)
theorem t93434_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,6,7,9,5] [] [] t93434 = true := by
  decide +kernel
def t93433 : CertTree := (.conflictDup 3 5 6 8)
theorem t93433_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,6,7,0,5] [] [] t93433 = true := by
  decide +kernel
def t93432 : CertTree := (.conflictDup 2 4 6 8)
theorem t93432_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,6,7,0,5] [] [] t93432 = true := by
  decide +kernel
def t93431 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93431_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,6,7,0,5] [9] [] t93431 = true := by
  decide +kernel
def t93430 : CertTree := (.branch false t133062 [(2,t133063),(5,t133064)])
theorem t93430_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,6,7,9,5] [] [] t93430 = true := by
  dsimp only [t93430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133062_ok,t133063_ok,t133064_ok]
  decide +kernel
def t93429 : CertTree := (.branch false t133059 [(2,t133060),(8,t133061)])
theorem t93429_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,6,7,0,5] [] [] t93429 = true := by
  dsimp only [t93429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133059_ok,t133060_ok,t133061_ok]
  decide +kernel
def t93428 : CertTree := (.conflictDup 2 4 6 8)
theorem t93428_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,6,7,0,5] [] [] t93428 = true := by
  decide +kernel
def t93427 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93427_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,6,7,0,5] [9] [] t93427 = true := by
  decide +kernel
def t93426 : CertTree := (.conflictDup 6 8 8 10)
theorem t93426_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,6,8,9,5] [] [] t93426 = true := by
  decide +kernel
def t93425 : CertTree := (.conflictDup 3 5 5 7)
theorem t93425_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,6,8,0,5] [] [] t93425 = true := by
  decide +kernel
def t93424 : CertTree := (.conflictDup 1 4 6 8)
theorem t93424_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,6,8,0,5] [] [] t93424 = true := by
  decide +kernel
def t93423 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93423_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,6,8,0,5] [9] [] t93423 = true := by
  decide +kernel
def t93422 : CertTree := (.branch false t133056 [(2,t133057),(7,t133058)])
theorem t93422_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,6,0,9,5] [] [] t93422 = true := by
  dsimp only [t93422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133056_ok,t133057_ok,t133058_ok]
  decide +kernel
def t93421 : CertTree := (.conflictDup 4 6 6 8)
theorem t93421_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,6,9,0,5] [] [] t93421 = true := by
  decide +kernel
def t93420 : CertTree := (.conflictDup 2 4 5 7)
theorem t93420_ok : checkTreeNode 11 72 10 [2,1,9,4,8,7,6,0,0,5] [] [] t93420 = true := by
  decide +kernel
def t93419 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93419_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,6,0,0,5] [9] [] t93419 = true := by
  decide +kernel
def t93418 : CertTree := (.branch false t133053 [(2,t133054),(5,t133055)])
theorem t93418_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,6,9,8,5] [] [] t93418 = true := by
  dsimp only [t93418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133053_ok,t133054_ok,t133055_ok]
  decide +kernel
def t93417 : CertTree := (.branch false t133050 [(2,t133051),(7,t133052)])
theorem t93417_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,6,0,8,5] [] [] t93417 = true := by
  dsimp only [t93417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133050_ok,t133051_ok,t133052_ok]
  decide +kernel
def t93416 : CertTree := (.conflictDup 2 4 8 10)
theorem t93416_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,6,0,8,5] [] [] t93416 = true := by
  decide +kernel
def t93415 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t93415_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,6,0,8,5] [9] [] t93415 = true := by
  decide +kernel
def t93414 : CertTree := (.conflictDup 6 8 8 10)
theorem t93414_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,6,8,9,5] [] [] t93414 = true := by
  decide +kernel
def t93413 : CertTree := (.branch false t133047 [(2,t133048),(8,t133049)])
theorem t93413_ok : checkTreeNode 11 72 10 [2,1,0,4,7,9,6,8,0,5] [] [] t93413 = true := by
  dsimp only [t93413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133047_ok,t133048_ok,t133049_ok]
  decide +kernel
def t93412 : CertTree := (.conflictDup 1 4 6 8)
theorem t93412_ok : checkTreeNode 11 72 10 [2,1,9,4,7,0,6,8,0,5] [] [] t93412 = true := by
  decide +kernel
def t93411 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93411_ok : checkTreeNode 11 72 10 [2,1,0,4,7,0,6,8,0,5] [9] [] t93411 = true := by
  decide +kernel
def t93410 : CertTree := (.conflictDup 5 7 8 10)
theorem t93410_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,6,0,9,5] [] [] t93410 = true := by
  decide +kernel
def t93409 : CertTree := (.conflictDup 4 6 6 8)
theorem t93409_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,6,9,0,5] [] [] t93409 = true := by
  decide +kernel
def t93408 : CertTree := (.conflictDup 1 4 5 7)
theorem t93408_ok : checkTreeNode 11 72 10 [2,1,9,4,7,8,6,0,0,5] [] [] t93408 = true := by
  decide +kernel
def t93407 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93407_ok : checkTreeNode 11 72 10 [2,1,0,4,7,8,6,0,0,5] [9] [] t93407 = true := by
  decide +kernel
def t93406 : CertTree := (.conflictDup 5 7 7 9)
theorem t93406_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,9,8,7,5] [] [] t93406 = true := by
  decide +kernel
def t93405 : CertTree := (.conflictDup 4 6 7 9)
theorem t93405_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,0,8,7,5] [] [] t93405 = true := by
  decide +kernel
def t93404 : CertTree := (.conflictDup 0 3 8 10)
theorem t93404_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,0,8,7,5] [] [] t93404 = true := by
  decide +kernel
def t93403 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93403_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,0,8,7,5] [9] [] t93403 = true := by
  decide +kernel
def t93402 : CertTree := (.branch false t133044 [(2,t133045),(4,t133046)])
theorem t93402_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,8,9,7,5] [] [] t93402 = true := by
  dsimp only [t93402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133044_ok,t133045_ok,t133046_ok]
  decide +kernel
def t93401 : CertTree := (.branch false t133041 [(2,t133042),(7,t133043)])
theorem t93401_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,8,0,7,5] [] [] t93401 = true := by
  dsimp only [t93401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133041_ok,t133042_ok,t133043_ok]
  decide +kernel
def t93400 : CertTree := (.conflictDup 0 3 8 10)
theorem t93400_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,8,0,7,5] [] [] t93400 = true := by
  decide +kernel
def t93399 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t93399_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,8,0,7,5] [9] [] t93399 = true := by
  decide +kernel
def t93398 : CertTree := (.conflictDup 5 7 7 9)
theorem t93398_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,9,7,8,5] [] [] t93398 = true := by
  decide +kernel
def t93397 : CertTree := (.conflictDup 3 5 8 10)
theorem t93397_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,0,7,8,5] [] [] t93397 = true := by
  decide +kernel
def t93396 : CertTree := (.conflictDup 2 4 8 10)
theorem t93396_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,0,7,8,5] [] [] t93396 = true := by
  decide +kernel
def t93395 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93395_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,0,7,8,5] [9] [] t93395 = true := by
  decide +kernel
def t93394 : CertTree := (.conflictDup 5 7 8 10)
theorem t93394_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,8,7,9,5] [] [] t93394 = true := by
  decide +kernel
def t93393 : CertTree := (.conflictDup 4 6 6 8)
theorem t93393_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,8,7,0,5] [] [] t93393 = true := by
  decide +kernel
def t93392 : CertTree := (.conflictDup 1 4 5 7)
theorem t93392_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,8,7,0,5] [] [] t93392 = true := by
  decide +kernel
def t93391 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93391_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,8,7,0,5] [9] [] t93391 = true := by
  decide +kernel
def t93390 : CertTree := (.conflictDup 4 6 8 10)
theorem t93390_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,0,7,9,5] [] [] t93390 = true := by
  decide +kernel
def t93389 : CertTree := (.branch false t133038 [(2,t133039),(8,t133040)])
theorem t93389_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,9,7,0,5] [] [] t93389 = true := by
  dsimp only [t93389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133038_ok,t133039_ok,t133040_ok]
  decide +kernel
def t93388 : CertTree := (.conflictDup 1 4 4 6)
theorem t93388_ok : checkTreeNode 11 72 10 [2,1,9,4,8,6,0,7,0,5] [] [] t93388 = true := by
  decide +kernel
def t93387 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93387_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,0,7,0,5] [9] [] t93387 = true := by
  decide +kernel
def t93386 : CertTree := (.branch false t133035 [(2,t133036),(4,t133037)])
theorem t93386_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,7,8,9,5] [] [] t93386 = true := by
  dsimp only [t93386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133035_ok,t133036_ok,t133037_ok]
  decide +kernel
def t93385 : CertTree := (.conflictDup 4 6 6 8)
theorem t93385_ok : checkTreeNode 11 72 10 [2,1,0,4,9,6,7,8,0,5] [] [] t93385 = true := by
  decide +kernel
def t93384 : CertTree := (.conflictDup 2 4 5 7)
theorem t93384_ok : checkTreeNode 11 72 10 [2,1,9,4,0,6,7,8,0,5] [] [] t93384 = true := by
  decide +kernel
def t93383 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t93383_ok : checkTreeNode 11 72 10 [2,1,0,4,0,6,7,8,0,5] [9] [] t93383 = true := by
  decide +kernel
def t93382 : CertTree := (.conflictDup 4 6 8 10)
theorem t93382_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,7,0,9,5] [] [] t93382 = true := by
  decide +kernel
def t93381 : CertTree := (.branch false t133032 [(2,t133033),(8,t133034)])
theorem t93381_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,7,9,0,5] [] [] t93381 = true := by
  dsimp only [t93381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133032_ok,t133033_ok,t133034_ok]
  decide +kernel
def t93380 : CertTree := (.conflictDup 2 4 5 7)
theorem t93380_ok : checkTreeNode 11 72 10 [2,1,9,4,8,6,7,0,0,5] [] [] t93380 = true := by
  decide +kernel
def t93379 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93379_ok : checkTreeNode 11 72 10 [2,1,0,4,8,6,7,0,0,5] [9] [] t93379 = true := by
  decide +kernel
def t93378 : CertTree := (.conflictDup 3 6 7 9)
theorem t93378_ok : checkTreeNode 11 72 10 [2,1,0,4,7,6,0,8,9,5] [] [] t93378 = true := by
  decide +kernel
def t93377 : CertTree := (.conflictDup 3 6 6 8)
theorem t93377_ok : checkTreeNode 11 72 10 [2,1,0,4,7,6,9,8,0,5] [] [] t93377 = true := by
  decide +kernel
def t93376 : CertTree := (.conflictDup 2 4 4 6)
theorem t93376_ok : checkTreeNode 11 72 10 [2,1,9,4,7,6,0,8,0,5] [] [] t93376 = true := by
  decide +kernel
def t93375 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93375_ok : checkTreeNode 11 72 10 [2,1,0,4,7,6,0,8,0,5] [9] [] t93375 = true := by
  decide +kernel
def t93374 : CertTree := (.conflictDup 5 7 8 10)
theorem t93374_ok : checkTreeNode 11 72 10 [2,1,0,4,7,6,8,0,9,5] [] [] t93374 = true := by
  decide +kernel
def t93373 : CertTree := (.conflictDup 3 6 6 8)
theorem t93373_ok : checkTreeNode 11 72 10 [2,1,0,4,7,6,8,9,0,5] [] [] t93373 = true := by
  decide +kernel
def t93372 : CertTree := (.conflictDup 1 4 5 7)
theorem t93372_ok : checkTreeNode 11 72 10 [2,1,9,4,7,6,8,0,0,5] [] [] t93372 = true := by
  decide +kernel
def t93371 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93371_ok : checkTreeNode 11 72 10 [2,1,0,4,7,6,8,0,0,5] [9] [] t93371 = true := by
  decide +kernel
def t56594 : CertTree := (.branch false t93479 [(2,t93480),(4,t93481),(5,t93482)])
theorem t56594_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,8,6,7,5] [] [] t56594 = true := by
  dsimp only [t56594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93479_ok,t93480_ok,t93481_ok,t93482_ok]
  decide +kernel
def t56593 : CertTree := (.branch false t93475 [(2,t93476),(4,t93477),(6,t93478)])
theorem t56593_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,0,6,7,5] [] [] t56593 = true := by
  dsimp only [t56593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93475_ok,t93476_ok,t93477_ok,t93478_ok]
  decide +kernel
def t56592 : CertTree := (.conflictDup 3 5 8 10)
theorem t56592_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,0,6,7,5] [] [] t56592 = true := by
  decide +kernel
def t56591 : CertTree := (.conflictDup 2 4 8 10)
theorem t56591_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,0,6,7,5] [] [] t56591 = true := by
  decide +kernel
def t56590 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t56590_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,0,6,7,5] [8] [] t56590 = true := by
  decide +kernel
def t56589 : CertTree := (.conflictDup 6 8 8 10)
theorem t56589_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,6,8,5] [] [] t56589 = true := by
  decide +kernel
def t56588 : CertTree := (.branch false t93471 [(2,t93472),(4,t93473),(8,t93474)])
theorem t56588_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,7,6,0,5] [] [] t56588 = true := by
  dsimp only [t56588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93471_ok,t93472_ok,t93473_ok,t93474_ok]
  decide +kernel
def t56587 : CertTree := (.branch false t93467 [(2,t93468),(5,t93469),(8,t93470)])
theorem t56587_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,7,6,0,5] [] [] t56587 = true := by
  dsimp only [t56587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93467_ok,t93468_ok,t93469_ok,t93470_ok]
  decide +kernel
def t56586 : CertTree := (.conflictDup 1 4 6 8)
theorem t56586_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,7,6,0,5] [] [] t56586 = true := by
  decide +kernel
def t56585 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t56585_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,6,0,5] [8] [] t56585 = true := by
  decide +kernel
def t56584 : CertTree := (.branch false t93463 [(2,t93464),(4,t93465),(6,t93466)])
theorem t56584_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,6,8,5] [] [] t56584 = true := by
  dsimp only [t56584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93463_ok,t93464_ok,t93465_ok,t93466_ok]
  decide +kernel
def t56583 : CertTree := (.branch false t93459 [(2,t93460),(4,t93461),(8,t93462)])
theorem t56583_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,8,6,0,5] [] [] t56583 = true := by
  dsimp only [t56583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93459_ok,t93460_ok,t93461_ok,t93462_ok]
  decide +kernel
def t56582 : CertTree := (.branch false t93455 [(2,t93456),(6,t93457),(8,t93458)])
theorem t56582_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,0,6,0,5] [] [] t56582 = true := by
  dsimp only [t56582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93455_ok,t93456_ok,t93457_ok,t93458_ok]
  decide +kernel
def t56581 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t56581_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,0,6,0,5] [] [] t56581 = true := by
  decide +kernel
def t56580 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t56580_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,6,0,5] [8] [] t56580 = true := by
  decide +kernel
def t56579 : CertTree := (.branch false t93451 [(2,t93452),(5,t93453),(6,t93454)])
theorem t56579_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,0,6,8,5] [] [] t56579 = true := by
  dsimp only [t56579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93451_ok,t93452_ok,t93453_ok,t93454_ok]
  decide +kernel
def t56578 : CertTree := (.branch false t93447 [(2,t93448),(5,t93449),(8,t93450)])
theorem t56578_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,8,6,0,5] [] [] t56578 = true := by
  dsimp only [t56578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93447_ok,t93448_ok,t93449_ok,t93450_ok]
  decide +kernel
def t56577 : CertTree := (.branch false t93443 [(2,t93444),(6,t93445),(8,t93446)])
theorem t56577_ok : checkTreeNode 11 72 9 [2,1,0,4,7,8,0,6,0,5] [] [] t56577 = true := by
  dsimp only [t56577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93443_ok,t93444_ok,t93445_ok,t93446_ok]
  decide +kernel
def t56576 : CertTree := (.conflictDup 0 3 3 5)
theorem t56576_ok : checkTreeNode 11 72 9 [2,1,8,4,7,0,0,6,0,5] [] [] t56576 = true := by
  decide +kernel
def t56575 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56575_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,0,6,0,5] [8] [] t56575 = true := by
  decide +kernel
def t56574 : CertTree := (.branch false t93439 [(2,t93440),(4,t93441),(5,t93442)])
theorem t56574_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,8,7,5] [] [] t56574 = true := by
  dsimp only [t56574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93439_ok,t93440_ok,t93441_ok,t93442_ok]
  decide +kernel
def t56573 : CertTree := (.branch false t93435 [(2,t93436),(4,t93437),(7,t93438)])
theorem t56573_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,6,0,7,5] [] [] t56573 = true := by
  dsimp only [t56573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93435_ok,t93436_ok,t93437_ok,t93438_ok]
  decide +kernel
def t56572 : CertTree := (.conflictDup 3 5 8 10)
theorem t56572_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,6,0,7,5] [] [] t56572 = true := by
  decide +kernel
def t56571 : CertTree := (.conflictDup 2 4 8 10)
theorem t56571_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,6,0,7,5] [] [] t56571 = true := by
  decide +kernel
def t56570 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t56570_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,0,7,5] [8] [] t56570 = true := by
  decide +kernel
def t56569 : CertTree := (.conflictDup 6 8 8 10)
theorem t56569_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,7,8,5] [] [] t56569 = true := by
  decide +kernel
def t56568 : CertTree := (.branch false t93431 [(2,t93432),(4,t93433),(8,t93434)])
theorem t56568_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,6,7,0,5] [] [] t56568 = true := by
  dsimp only [t56568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93431_ok,t93432_ok,t93433_ok,t93434_ok]
  decide +kernel
def t56567 : CertTree := (.branch false t93427 [(2,t93428),(5,t93429),(8,t93430)])
theorem t56567_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,6,7,0,5] [] [] t56567 = true := by
  dsimp only [t56567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93427_ok,t93428_ok,t93429_ok,t93430_ok]
  decide +kernel
def t56566 : CertTree := (.conflictDup 1 4 6 8)
theorem t56566_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,6,7,0,5] [] [] t56566 = true := by
  decide +kernel
def t56565 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t56565_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,6,7,0,5] [8] [] t56565 = true := by
  decide +kernel
def t56564 : CertTree := (.conflictDup 5 7 8 10)
theorem t56564_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,6,0,8,5] [] [] t56564 = true := by
  decide +kernel
def t56563 : CertTree := (.branch false t93423 [(2,t93424),(4,t93425),(8,t93426)])
theorem t56563_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,6,8,0,5] [] [] t56563 = true := by
  dsimp only [t56563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93423_ok,t93424_ok,t93425_ok,t93426_ok]
  decide +kernel
def t56562 : CertTree := (.branch false t93419 [(2,t93420),(7,t93421),(8,t93422)])
theorem t56562_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,6,0,0,5] [] [] t56562 = true := by
  dsimp only [t56562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93419_ok,t93420_ok,t93421_ok,t93422_ok]
  decide +kernel
def t56561 : CertTree := (.conflictDup 1 4 5 7)
theorem t56561_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,6,0,0,5] [] [] t56561 = true := by
  decide +kernel
def t56560 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t56560_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,6,0,0,5] [8] [] t56560 = true := by
  decide +kernel
def t56559 : CertTree := (.branch false t93415 [(2,t93416),(5,t93417),(7,t93418)])
theorem t56559_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,6,0,8,5] [] [] t56559 = true := by
  dsimp only [t56559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93415_ok,t93416_ok,t93417_ok,t93418_ok]
  decide +kernel
def t56558 : CertTree := (.branch false t93411 [(2,t93412),(5,t93413),(8,t93414)])
theorem t56558_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,6,8,0,5] [] [] t56558 = true := by
  dsimp only [t56558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93411_ok,t93412_ok,t93413_ok,t93414_ok]
  decide +kernel
def t56557 : CertTree := (.branch false t93407 [(2,t93408),(7,t93409),(8,t93410)])
theorem t56557_ok : checkTreeNode 11 72 9 [2,1,0,4,7,8,6,0,0,5] [] [] t56557 = true := by
  dsimp only [t56557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93407_ok,t93408_ok,t93409_ok,t93410_ok]
  decide +kernel
def t56556 : CertTree := (.conflictDup 0 3 3 5)
theorem t56556_ok : checkTreeNode 11 72 9 [2,1,8,4,7,0,6,0,0,5] [] [] t56556 = true := by
  decide +kernel
def t56555 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t56555_ok : checkTreeNode 11 72 9 [2,1,0,4,7,0,6,0,0,5] [8] [] t56555 = true := by
  decide +kernel
def t56554 : CertTree := (.branch false t93403 [(2,t93404),(4,t93405),(6,t93406)])
theorem t56554_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,8,7,5] [] [] t56554 = true := by
  dsimp only [t56554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93403_ok,t93404_ok,t93405_ok,t93406_ok]
  decide +kernel
def t56553 : CertTree := (.branch false t93399 [(2,t93400),(4,t93401),(7,t93402)])
theorem t56553_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,8,0,7,5] [] [] t56553 = true := by
  dsimp only [t56553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93399_ok,t93400_ok,t93401_ok,t93402_ok]
  decide +kernel
def t56552 : CertTree := (.conflictDup 3 5 8 10)
theorem t56552_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,0,0,7,5] [] [] t56552 = true := by
  decide +kernel
def t56551 : CertTree := (.conflictDup 2 4 8 10)
theorem t56551_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,0,0,7,5] [] [] t56551 = true := by
  decide +kernel
def t56550 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t56550_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,0,7,5] [8] [] t56550 = true := by
  decide +kernel
def t56549 : CertTree := (.branch false t93395 [(2,t93396),(4,t93397),(6,t93398)])
theorem t56549_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,7,8,5] [] [] t56549 = true := by
  dsimp only [t56549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93395_ok,t93396_ok,t93397_ok,t93398_ok]
  decide +kernel
def t56548 : CertTree := (.branch false t93391 [(2,t93392),(4,t93393),(8,t93394)])
theorem t56548_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,8,7,0,5] [] [] t56548 = true := by
  dsimp only [t56548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93391_ok,t93392_ok,t93393_ok,t93394_ok]
  decide +kernel
def t56547 : CertTree := (.branch false t93387 [(2,t93388),(6,t93389),(8,t93390)])
theorem t56547_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,0,7,0,5] [] [] t56547 = true := by
  dsimp only [t56547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93387_ok,t93388_ok,t93389_ok,t93390_ok]
  decide +kernel
def t56546 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t56546_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,0,7,0,5] [] [] t56546 = true := by
  decide +kernel
def t56545 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t56545_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,0,7,0,5] [8] [] t56545 = true := by
  decide +kernel
def t56544 : CertTree := (.conflictDup 5 7 8 10)
theorem t56544_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,7,0,8,5] [] [] t56544 = true := by
  decide +kernel
def t56543 : CertTree := (.branch false t93383 [(2,t93384),(4,t93385),(8,t93386)])
theorem t56543_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,7,8,0,5] [] [] t56543 = true := by
  dsimp only [t56543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93383_ok,t93384_ok,t93385_ok,t93386_ok]
  decide +kernel
def t56542 : CertTree := (.branch false t93379 [(2,t93380),(7,t93381),(8,t93382)])
theorem t56542_ok : checkTreeNode 11 72 9 [2,1,0,4,8,6,7,0,0,5] [] [] t56542 = true := by
  dsimp only [t56542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93379_ok,t93380_ok,t93381_ok,t93382_ok]
  decide +kernel
def t56541 : CertTree := (.conflictDup 1 4 5 7)
theorem t56541_ok : checkTreeNode 11 72 9 [2,1,8,4,0,6,7,0,0,5] [] [] t56541 = true := by
  decide +kernel
def t56540 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t56540_ok : checkTreeNode 11 72 9 [2,1,0,4,0,6,7,0,0,5] [8] [] t56540 = true := by
  decide +kernel
def t56539 : CertTree := (.conflictDup 4 6 8 10)
theorem t56539_ok : checkTreeNode 11 72 9 [2,1,0,4,7,6,0,0,8,5] [] [] t56539 = true := by
  decide +kernel
def t56538 : CertTree := (.branch false t93375 [(2,t93376),(6,t93377),(8,t93378)])
theorem t56538_ok : checkTreeNode 11 72 9 [2,1,0,4,7,6,0,8,0,5] [] [] t56538 = true := by
  dsimp only [t56538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93375_ok,t93376_ok,t93377_ok,t93378_ok]
  decide +kernel
def t56537 : CertTree := (.branch false t93371 [(2,t93372),(7,t93373),(8,t93374)])
theorem t56537_ok : checkTreeNode 11 72 9 [2,1,0,4,7,6,8,0,0,5] [] [] t56537 = true := by
  dsimp only [t56537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93371_ok,t93372_ok,t93373_ok,t93374_ok]
  decide +kernel
def t56536 : CertTree := (.conflictDup 1 4 4 6)
theorem t56536_ok : checkTreeNode 11 72 9 [2,1,8,4,7,6,0,0,0,5] [] [] t56536 = true := by
  decide +kernel
def t56535 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t56535_ok : checkTreeNode 11 72 9 [2,1,0,4,7,6,0,0,0,5] [8] [] t56535 = true := by
  decide +kernel
def t29117 : CertTree := (.branch false t56590 [(2,t56591),(4,t56592),(5,t56593),(6,t56594)])
theorem t29117_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,6,7,5] [] [] t29117 = true := by
  dsimp only [t29117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56590_ok,t56591_ok,t56592_ok,t56593_ok,t56594_ok]
  decide +kernel
def t29116 : CertTree := (.branch false t56585 [(2,t56586),(4,t56587),(5,t56588),(8,t56589)])
theorem t29116_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,7,6,0,5] [] [] t29116 = true := by
  dsimp only [t29116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56585_ok,t56586_ok,t56587_ok,t56588_ok,t56589_ok]
  decide +kernel
def t29115 : CertTree := (.branch false t56580 [(2,t56581),(4,t56582),(6,t56583),(8,t56584)])
theorem t29115_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,0,6,0,5] [] [] t29115 = true := by
  dsimp only [t29115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56580_ok,t56581_ok,t56582_ok,t56583_ok,t56584_ok]
  decide +kernel
def t29114 : CertTree := (.branch false t56575 [(2,t56576),(5,t56577),(6,t56578),(8,t56579)])
theorem t29114_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,0,6,0,5] [] [] t29114 = true := by
  dsimp only [t29114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56575_ok,t56576_ok,t56577_ok,t56578_ok,t56579_ok]
  decide +kernel
def t29113 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t29113_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,0,6,0,5] [] [] t29113 = true := by
  decide +kernel
def t29112 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t29112_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,6,0,5] [7] [] t29112 = true := by
  decide +kernel
def t29111 : CertTree := (.branch false t56570 [(2,t56571),(4,t56572),(5,t56573),(7,t56574)])
theorem t29111_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,0,7,5] [] [] t29111 = true := by
  dsimp only [t29111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56570_ok,t56571_ok,t56572_ok,t56573_ok,t56574_ok]
  decide +kernel
def t29110 : CertTree := (.branch false t56565 [(2,t56566),(4,t56567),(5,t56568),(8,t56569)])
theorem t29110_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,7,0,5] [] [] t29110 = true := by
  dsimp only [t29110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56565_ok,t56566_ok,t56567_ok,t56568_ok,t56569_ok]
  decide +kernel
def t29109 : CertTree := (.branch false t56560 [(2,t56561),(4,t56562),(7,t56563),(8,t56564)])
theorem t29109_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,6,0,0,5] [] [] t29109 = true := by
  dsimp only [t29109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56560_ok,t56561_ok,t56562_ok,t56563_ok,t56564_ok]
  decide +kernel
def t29108 : CertTree := (.branch false t56555 [(2,t56556),(5,t56557),(7,t56558),(8,t56559)])
theorem t29108_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,6,0,0,5] [] [] t29108 = true := by
  dsimp only [t29108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56555_ok,t56556_ok,t56557_ok,t56558_ok,t56559_ok]
  decide +kernel
def t29107 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t29107_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,6,0,0,5] [] [] t29107 = true := by
  decide +kernel
def t29106 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t29106_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,6,0,0,5] [7] [] t29106 = true := by
  decide +kernel
def t29105 : CertTree := (.branch false t56550 [(2,t56551),(4,t56552),(6,t56553),(7,t56554)])
theorem t29105_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,0,7,5] [] [] t29105 = true := by
  dsimp only [t29105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56550_ok,t56551_ok,t56552_ok,t56553_ok,t56554_ok]
  decide +kernel
def t29104 : CertTree := (.branch false t56545 [(2,t56546),(4,t56547),(6,t56548),(8,t56549)])
theorem t29104_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,7,0,5] [] [] t29104 = true := by
  dsimp only [t29104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56545_ok,t56546_ok,t56547_ok,t56548_ok,t56549_ok]
  decide +kernel
def t29103 : CertTree := (.branch false t56540 [(2,t56541),(4,t56542),(7,t56543),(8,t56544)])
theorem t29103_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,7,0,0,5] [] [] t29103 = true := by
  dsimp only [t29103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56540_ok,t56541_ok,t56542_ok,t56543_ok,t56544_ok]
  decide +kernel
def t29102 : CertTree := (.branch false t56535 [(2,t56536),(6,t56537),(7,t56538),(8,t56539)])
theorem t29102_ok : checkTreeNode 11 72 8 [2,1,0,4,7,6,0,0,0,5] [] [] t29102 = true := by
  dsimp only [t29102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56535_ok,t56536_ok,t56537_ok,t56538_ok,t56539_ok]
  decide +kernel
def t29101 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t29101_ok : checkTreeNode 11 72 8 [2,1,7,4,0,6,0,0,0,5] [] [] t29101 = true := by
  decide +kernel
def t29100 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t29100_ok : checkTreeNode 11 72 8 [2,1,0,4,0,6,0,0,0,5] [7] [] t29100 = true := by
  decide +kernel
def t12128 : CertTree := (.branch false t29112 [(2,t29113),(4,t29114),(5,t29115),(6,t29116),(8,t29117)])
theorem t12128_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,6,0,5] [] [] t12128 = true := by
  dsimp only [t12128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29112_ok,t29113_ok,t29114_ok,t29115_ok,t29116_ok,t29117_ok]
  decide +kernel
def t12127 : CertTree := (.branch false t29106 [(2,t29107),(4,t29108),(5,t29109),(7,t29110),(8,t29111)])
theorem t12127_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,6,0,0,5] [] [] t12127 = true := by
  dsimp only [t12127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29106_ok,t29107_ok,t29108_ok,t29109_ok,t29110_ok,t29111_ok]
  decide +kernel
def t12126 : CertTree := (.branch false t29100 [(2,t29101),(4,t29102),(6,t29103),(7,t29104),(8,t29105)])
theorem t12126_ok : checkTreeNode 11 72 7 [2,1,0,4,0,6,0,0,0,5] [] [] t12126 = true := by
  dsimp only [t12126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29100_ok,t29101_ok,t29102_ok,t29103_ok,t29104_ok,t29105_ok]
  decide +kernel
end Pure11L72
