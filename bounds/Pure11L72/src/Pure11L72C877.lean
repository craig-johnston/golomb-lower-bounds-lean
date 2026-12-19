import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227831 : CertTree := (.conflictDup 2 5 7 10)
theorem t227831_ok : checkTreeNode 11 72 16 [4,1,15,7,3,6,8,12,11,2] [] [] t227831 = true := by
  decide +kernel
def t227830 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227830_ok : checkTreeNode 11 72 16 [4,1,0,7,3,6,8,12,11,2] [15] [] t227830 = true := by
  decide +kernel
def t224581 : CertTree := (.conflictDup 3 5 7 10)
theorem t224581_ok : checkTreeNode 11 72 15 [4,1,11,14,3,6,13,7,8,2] [] [] t224581 = true := by
  decide +kernel
def t224580 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t224580_ok : checkTreeNode 11 72 15 [4,1,11,0,3,6,13,7,8,2] [14] [] t224580 = true := by
  decide +kernel
def t224579 : CertTree := (.conflictDup 3 7 7 9)
theorem t224579_ok : checkTreeNode 11 72 15 [4,1,0,8,3,6,7,14,10,2] [] [] t224579 = true := by
  decide +kernel
def t224578 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t224578_ok : checkTreeNode 11 72 15 [4,1,14,8,3,6,7,0,10,2] [] [] t224578 = true := by
  decide +kernel
def t224577 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c518828c2)] [])
theorem t224577_ok : checkTreeNode 11 72 15 [4,1,0,8,3,6,7,0,10,2] [14] [] t224577 = true := by
  decide +kernel
def t224576 : CertTree := (.branch false t227830 [(2,t227831)])
theorem t224576_ok : checkTreeNode 11 72 15 [4,1,0,7,3,6,8,12,11,2] [] [] t224576 = true := by
  dsimp only [t224576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227830_ok,t227831_ok]
  decide +kernel
def t224575 : CertTree := (.conflictDup 1 5 7 10)
theorem t224575_ok : checkTreeNode 11 72 15 [4,1,7,14,3,6,11,10,13,2] [] [] t224575 = true := by
  decide +kernel
def t224574 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224574_ok : checkTreeNode 11 72 15 [4,1,7,0,3,6,11,10,13,2] [14] [] t224574 = true := by
  decide +kernel
def t224573 : CertTree := (.conflictDup 0 4 7 10)
theorem t224573_ok : checkTreeNode 11 72 15 [4,1,7,14,3,6,10,11,13,2] [] [] t224573 = true := by
  decide +kernel
def t224572 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224572_ok : checkTreeNode 11 72 15 [4,1,7,0,3,6,10,11,13,2] [14] [] t224572 = true := by
  decide +kernel
def t224571 : CertTree := (.conflictDup 0 4 7 10)
theorem t224571_ok : checkTreeNode 11 72 15 [4,1,14,6,3,8,7,13,10,2] [] [] t224571 = true := by
  decide +kernel
def t224570 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224570_ok : checkTreeNode 11 72 15 [4,1,0,6,3,8,7,13,10,2] [14] [] t224570 = true := by
  decide +kernel
def t224569 : CertTree := (.conflictDup 0 4 7 10)
theorem t224569_ok : checkTreeNode 11 72 15 [4,1,14,6,3,7,8,12,11,2] [] [] t224569 = true := by
  decide +kernel
def t224568 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224568_ok : checkTreeNode 11 72 15 [4,1,0,6,3,7,8,12,11,2] [14] [] t224568 = true := by
  decide +kernel
def t217136 : CertTree := (.conflictDup 0 4 6 10)
theorem t217136_ok : checkTreeNode 11 72 14 [4,1,13,11,3,6,12,7,8,2] [] [] t217136 = true := by
  decide +kernel
def t217135 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t217135_ok : checkTreeNode 11 72 14 [4,1,0,11,3,6,12,7,8,2] [13] [] t217135 = true := by
  decide +kernel
def t217134 : CertTree := (.branch false t224580 [(3,t224581)])
theorem t217134_ok : checkTreeNode 11 72 14 [4,1,11,0,3,6,13,7,8,2] [] [] t217134 = true := by
  dsimp only [t217134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224580_ok,t224581_ok]
  decide +kernel
def t217133 : CertTree := (.conflictDup 0 3 3 5)
theorem t217133_ok : checkTreeNode 11 72 14 [4,1,11,13,3,6,0,7,8,2] [] [] t217133 = true := by
  decide +kernel
def t217132 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t217132_ok : checkTreeNode 11 72 14 [4,1,11,0,3,6,0,7,8,2] [13] [] t217132 = true := by
  decide +kernel
def t217131 : CertTree := (.branch false t224577 [(2,t224578),(7,t224579)])
theorem t217131_ok : checkTreeNode 11 72 14 [4,1,0,8,3,6,7,0,10,2] [] [] t217131 = true := by
  dsimp only [t217131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224577_ok,t224578_ok,t224579_ok]
  decide +kernel
def t217130 : CertTree := (.advance 5 7 t224576)
theorem t217130_ok : checkTreeNode 11 72 14 [4,1,0,7,3,6,8,12,11,2] [] [] t217130 = true := by
  dsimp only [t217130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224576_ok]
  decide +kernel
def t217129 : CertTree := (.branch false t224574 [(3,t224575)])
theorem t217129_ok : checkTreeNode 11 72 14 [4,1,7,0,3,6,11,10,13,2] [] [] t217129 = true := by
  dsimp only [t217129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224574_ok,t224575_ok]
  decide +kernel
def t217128 : CertTree := (.conflictDup 1 4 6 8)
theorem t217128_ok : checkTreeNode 11 72 14 [4,1,7,13,3,6,11,10,0,2] [] [] t217128 = true := by
  decide +kernel
def t217127 : CertTree := (.dual 1 [] [])
theorem t217127_ok : checkTreeNode 11 72 14 [4,1,7,0,3,6,11,10,0,2] [13] [] t217127 = true := by
  decide +kernel
def t217126 : CertTree := (.branch false t224572 [(3,t224573)])
theorem t217126_ok : checkTreeNode 11 72 14 [4,1,7,0,3,6,10,11,13,2] [] [] t217126 = true := by
  dsimp only [t217126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224572_ok,t224573_ok]
  decide +kernel
def t217125 : CertTree := (.conflictDup 1 4 6 8)
theorem t217125_ok : checkTreeNode 11 72 14 [4,1,7,13,3,6,10,11,0,2] [] [] t217125 = true := by
  decide +kernel
def t217124 : CertTree := (.dual 1 [] [])
theorem t217124_ok : checkTreeNode 11 72 14 [4,1,7,0,3,6,10,11,0,2] [13] [] t217124 = true := by
  decide +kernel
def t217123 : CertTree := (.conflictDup 0 5 6 9)
theorem t217123_ok : checkTreeNode 11 72 14 [4,1,13,6,3,11,12,7,8,2] [] [] t217123 = true := by
  decide +kernel
def t217122 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t217122_ok : checkTreeNode 11 72 14 [4,1,0,6,3,11,12,7,8,2] [13] [] t217122 = true := by
  decide +kernel
def t217121 : CertTree := (.branch false t224570 [(2,t224571)])
theorem t217121_ok : checkTreeNode 11 72 14 [4,1,0,6,3,8,7,13,10,2] [] [] t217121 = true := by
  dsimp only [t217121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224570_ok,t224571_ok]
  decide +kernel
def t217120 : CertTree := (.conflictDup 0 3 4 7)
theorem t217120_ok : checkTreeNode 11 72 14 [4,1,13,6,3,8,7,0,10,2] [] [] t217120 = true := by
  decide +kernel
def t217119 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t217119_ok : checkTreeNode 11 72 14 [4,1,0,6,3,8,7,0,10,2] [13] [] t217119 = true := by
  decide +kernel
def t217118 : CertTree := (.conflictDup 1 3 8 10)
theorem t217118_ok : checkTreeNode 11 72 14 [4,1,13,6,3,7,11,8,12,2] [] [] t217118 = true := by
  decide +kernel
def t217117 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217117_ok : checkTreeNode 11 72 14 [4,1,0,6,3,7,11,8,12,2] [13] [] t217117 = true := by
  decide +kernel
def t217116 : CertTree := (.branch false t224568 [(2,t224569)])
theorem t217116_ok : checkTreeNode 11 72 14 [4,1,0,6,3,7,8,12,11,2] [] [] t217116 = true := by
  dsimp only [t217116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224568_ok,t224569_ok]
  decide +kernel
def t217115 : CertTree := (.conflictDup 1 3 8 10)
theorem t217115_ok : checkTreeNode 11 72 14 [4,1,13,6,3,7,8,11,12,2] [] [] t217115 = true := by
  decide +kernel
def t217114 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217114_ok : checkTreeNode 11 72 14 [4,1,0,6,3,7,8,11,12,2] [13] [] t217114 = true := by
  decide +kernel
def t202103 : CertTree := (.branch false t217135 [(2,t217136)])
theorem t202103_ok : checkTreeNode 11 72 13 [4,1,0,11,3,6,12,7,8,2] [] [] t202103 = true := by
  dsimp only [t202103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217135_ok,t217136_ok]
  decide +kernel
def t202102 : CertTree := (.conflictDup 0 3 7 10)
theorem t202102_ok : checkTreeNode 11 72 13 [4,1,12,11,3,6,0,7,8,2] [] [] t202102 = true := by
  decide +kernel
def t202101 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t202101_ok : checkTreeNode 11 72 13 [4,1,0,11,3,6,0,7,8,2] [12] [] t202101 = true := by
  decide +kernel
def t202100 : CertTree := (.branch false t217132 [(3,t217133),(6,t217134)])
theorem t202100_ok : checkTreeNode 11 72 13 [4,1,11,0,3,6,0,7,8,2] [] [] t202100 = true := by
  dsimp only [t202100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217132_ok,t217133_ok,t217134_ok]
  decide +kernel
def t202099 : CertTree := (.conflictDup 3 6 7 10)
theorem t202099_ok : checkTreeNode 11 72 13 [4,1,0,12,3,6,7,11,8,2] [] [] t202099 = true := by
  decide +kernel
def t202098 : CertTree := (.conflictDup 1 3 5 7)
theorem t202098_ok : checkTreeNode 11 72 13 [4,1,12,0,3,6,7,11,8,2] [] [] t202098 = true := by
  decide +kernel
def t202097 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202097_ok : checkTreeNode 11 72 13 [4,1,0,0,3,6,7,11,8,2] [12] [] t202097 = true := by
  decide +kernel
def t202096 : CertTree := (.conflictDup 3 6 7 9)
theorem t202096_ok : checkTreeNode 11 72 13 [4,1,0,11,3,6,7,12,8,2] [] [] t202096 = true := by
  decide +kernel
def t202095 : CertTree := (.conflictDup 1 3 5 7)
theorem t202095_ok : checkTreeNode 11 72 13 [4,1,12,11,3,6,7,0,8,2] [] [] t202095 = true := by
  decide +kernel
def t202094 : CertTree := (.dual 4 [(1,p 0x22420e1c318818c2),(1,p 0x44841c18c6)] [])
theorem t202094_ok : checkTreeNode 11 72 13 [4,1,0,11,3,6,7,0,8,2] [12] [] t202094 = true := by
  decide +kernel
def t202093 : CertTree := (.advance 5 7 t217131)
theorem t202093_ok : checkTreeNode 11 72 13 [4,1,0,8,3,6,7,0,10,2] [] [] t202093 = true := by
  dsimp only [t202093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217131_ok]
  decide +kernel
def t202092 : CertTree := (.conflictDup 4 7 7 10)
theorem t202092_ok : checkTreeNode 11 72 13 [4,1,0,7,3,6,12,8,11,2] [] [] t202092 = true := by
  decide +kernel
def t202091 : CertTree := (.conflictDup 1 3 8 10)
theorem t202091_ok : checkTreeNode 11 72 13 [4,1,12,7,3,6,0,8,11,2] [] [] t202091 = true := by
  decide +kernel
def t202090 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t202090_ok : checkTreeNode 11 72 13 [4,1,0,7,3,6,0,8,11,2] [12] [] t202090 = true := by
  decide +kernel
def t202089 : CertTree := (.conflictDup 4 7 7 9)
theorem t202089_ok : checkTreeNode 11 72 13 [4,1,0,7,3,6,11,8,12,2] [] [] t202089 = true := by
  decide +kernel
def t202088 : CertTree := (.conflictDup 2 4 6 8)
theorem t202088_ok : checkTreeNode 11 72 13 [4,1,12,7,3,6,11,8,0,2] [] [] t202088 = true := by
  decide +kernel
def t202087 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202087_ok : checkTreeNode 11 72 13 [4,1,0,7,3,6,11,8,0,2] [12] [] t202087 = true := by
  decide +kernel
def t202086 : CertTree := (.advance 8 10 t217130)
theorem t202086_ok : checkTreeNode 11 72 13 [4,1,0,7,3,6,8,12,11,2] [] [] t202086 = true := by
  dsimp only [t202086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217130_ok]
  decide +kernel
def t202085 : CertTree := (.conflictDup 1 3 8 10)
theorem t202085_ok : checkTreeNode 11 72 13 [4,1,12,7,3,6,8,0,11,2] [] [] t202085 = true := by
  decide +kernel
def t202084 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202084_ok : checkTreeNode 11 72 13 [4,1,0,7,3,6,8,0,11,2] [12] [] t202084 = true := by
  decide +kernel
def t202083 : CertTree := (.conflictDup 5 7 8 10)
theorem t202083_ok : checkTreeNode 11 72 13 [4,1,0,7,3,6,8,11,12,2] [] [] t202083 = true := by
  decide +kernel
def t202082 : CertTree := (.conflictDup 2 4 6 8)
theorem t202082_ok : checkTreeNode 11 72 13 [4,1,12,7,3,6,8,11,0,2] [] [] t202082 = true := by
  decide +kernel
def t202081 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202081_ok : checkTreeNode 11 72 13 [4,1,0,7,3,6,8,11,0,2] [12] [] t202081 = true := by
  decide +kernel
def t202080 : CertTree := (.branch false t217127 [(3,t217128),(8,t217129)])
theorem t202080_ok : checkTreeNode 11 72 13 [4,1,7,0,3,6,11,10,0,2] [] [] t202080 = true := by
  dsimp only [t202080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217127_ok,t217128_ok,t217129_ok]
  decide +kernel
def t202079 : CertTree := (.branch false t217124 [(3,t217125),(8,t217126)])
theorem t202079_ok : checkTreeNode 11 72 13 [4,1,7,0,3,6,10,11,0,2] [] [] t202079 = true := by
  dsimp only [t202079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217124_ok,t217125_ok,t217126_ok]
  decide +kernel
def t202078 : CertTree := (.conflictDup 4 6 7 9)
theorem t202078_ok : checkTreeNode 11 72 13 [4,1,0,6,3,12,11,7,8,2] [] [] t202078 = true := by
  decide +kernel
def t202077 : CertTree := (.conflictDup 0 3 7 10)
theorem t202077_ok : checkTreeNode 11 72 13 [4,1,12,6,3,0,11,7,8,2] [] [] t202077 = true := by
  decide +kernel
def t202076 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202076_ok : checkTreeNode 11 72 13 [4,1,0,6,3,0,11,7,8,2] [12] [] t202076 = true := by
  decide +kernel
def t202075 : CertTree := (.branch false t217122 [(2,t217123)])
theorem t202075_ok : checkTreeNode 11 72 13 [4,1,0,6,3,11,12,7,8,2] [] [] t202075 = true := by
  dsimp only [t202075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217122_ok,t217123_ok]
  decide +kernel
def t202074 : CertTree := (.conflictDup 0 3 7 10)
theorem t202074_ok : checkTreeNode 11 72 13 [4,1,12,6,3,11,0,7,8,2] [] [] t202074 = true := by
  decide +kernel
def t202073 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t202073_ok : checkTreeNode 11 72 13 [4,1,0,6,3,11,0,7,8,2] [12] [] t202073 = true := by
  decide +kernel
def t202072 : CertTree := (.conflictDup 3 6 7 10)
theorem t202072_ok : checkTreeNode 11 72 13 [4,1,0,6,3,12,7,11,8,2] [] [] t202072 = true := by
  decide +kernel
def t202071 : CertTree := (.conflictDup 2 5 7 10)
theorem t202071_ok : checkTreeNode 11 72 13 [4,1,12,6,3,0,7,11,8,2] [] [] t202071 = true := by
  decide +kernel
def t202070 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202070_ok : checkTreeNode 11 72 13 [4,1,0,6,3,0,7,11,8,2] [12] [] t202070 = true := by
  decide +kernel
def t202069 : CertTree := (.conflictDup 3 6 7 9)
theorem t202069_ok : checkTreeNode 11 72 13 [4,1,0,6,3,11,7,12,8,2] [] [] t202069 = true := by
  decide +kernel
def t202068 : CertTree := (.conflictDup 2 4 5 7)
theorem t202068_ok : checkTreeNode 11 72 13 [4,1,12,6,3,11,7,0,8,2] [] [] t202068 = true := by
  decide +kernel
def t202067 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t202067_ok : checkTreeNode 11 72 13 [4,1,0,6,3,11,7,0,8,2] [12] [] t202067 = true := by
  decide +kernel
def t202066 : CertTree := (.branch false t217119 [(2,t217120),(7,t217121)])
theorem t202066_ok : checkTreeNode 11 72 13 [4,1,0,6,3,8,7,0,10,2] [] [] t202066 = true := by
  dsimp only [t202066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217119_ok,t217120_ok,t217121_ok]
  decide +kernel
def t202065 : CertTree := (.conflictDup 5 7 7 9)
theorem t202065_ok : checkTreeNode 11 72 13 [4,1,0,6,3,7,12,8,11,2] [] [] t202065 = true := by
  decide +kernel
def t202064 : CertTree := (.conflictDup 1 3 8 10)
theorem t202064_ok : checkTreeNode 11 72 13 [4,1,12,6,3,7,0,8,11,2] [] [] t202064 = true := by
  decide +kernel
def t202063 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t202063_ok : checkTreeNode 11 72 13 [4,1,0,6,3,7,0,8,11,2] [12] [] t202063 = true := by
  decide +kernel
def t202062 : CertTree := (.branch false t217117 [(2,t217118)])
theorem t202062_ok : checkTreeNode 11 72 13 [4,1,0,6,3,7,11,8,12,2] [] [] t202062 = true := by
  dsimp only [t202062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217117_ok,t217118_ok]
  decide +kernel
def t202061 : CertTree := (.conflictDup 1 4 6 8)
theorem t202061_ok : checkTreeNode 11 72 13 [4,1,12,6,3,7,11,8,0,2] [] [] t202061 = true := by
  decide +kernel
def t202060 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202060_ok : checkTreeNode 11 72 13 [4,1,0,6,3,7,11,8,0,2] [12] [] t202060 = true := by
  decide +kernel
def t202059 : CertTree := (.advance 8 10 t217116)
theorem t202059_ok : checkTreeNode 11 72 13 [4,1,0,6,3,7,8,12,11,2] [] [] t202059 = true := by
  dsimp only [t202059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217116_ok]
  decide +kernel
def t202058 : CertTree := (.conflictDup 1 3 8 10)
theorem t202058_ok : checkTreeNode 11 72 13 [4,1,12,6,3,7,8,0,11,2] [] [] t202058 = true := by
  decide +kernel
def t202057 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202057_ok : checkTreeNode 11 72 13 [4,1,0,6,3,7,8,0,11,2] [12] [] t202057 = true := by
  decide +kernel
def t202056 : CertTree := (.branch false t217114 [(2,t217115)])
theorem t202056_ok : checkTreeNode 11 72 13 [4,1,0,6,3,7,8,11,12,2] [] [] t202056 = true := by
  dsimp only [t202056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217114_ok,t217115_ok]
  decide +kernel
def t202055 : CertTree := (.conflictDup 1 4 6 8)
theorem t202055_ok : checkTreeNode 11 72 13 [4,1,12,6,3,7,8,11,0,2] [] [] t202055 = true := by
  decide +kernel
def t202054 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202054_ok : checkTreeNode 11 72 13 [4,1,0,6,3,7,8,11,0,2] [12] [] t202054 = true := by
  decide +kernel
def t175704 : CertTree := (.conflictDup 5 7 7 10)
theorem t175704_ok : checkTreeNode 11 72 12 [4,1,0,0,3,6,11,7,8,2] [] [] t175704 = true := by
  decide +kernel
def t175703 : CertTree := (.branch false t202101 [(2,t202102),(6,t202103)])
theorem t175703_ok : checkTreeNode 11 72 12 [4,1,0,11,3,6,0,7,8,2] [] [] t175703 = true := by
  dsimp only [t175703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202101_ok,t202102_ok,t202103_ok]
  decide +kernel
def t175702 : CertTree := (.advance 1 3 t202100)
theorem t175702_ok : checkTreeNode 11 72 12 [4,1,11,0,3,6,0,7,8,2] [] [] t175702 = true := by
  dsimp only [t175702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202100_ok]
  decide +kernel
def t175701 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t175701_ok : checkTreeNode 11 72 12 [4,1,0,0,3,6,0,7,8,2] [11] [] t175701 = true := by
  decide +kernel
def t175700 : CertTree := (.conflictDup 3 5 8 10)
theorem t175700_ok : checkTreeNode 11 72 12 [4,1,0,10,3,6,8,7,11,2] [] [] t175700 = true := by
  decide +kernel
def t175699 : CertTree := (.conflictDup 2 4 5 8)
theorem t175699_ok : checkTreeNode 11 72 12 [4,1,11,10,3,6,8,7,0,2] [] [] t175699 = true := by
  decide +kernel
def t175698 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175698_ok : checkTreeNode 11 72 12 [4,1,0,10,3,6,8,7,0,2] [11] [] t175698 = true := by
  decide +kernel
def t175697 : CertTree := (.branch false t202097 [(2,t202098),(3,t202099)])
theorem t175697_ok : checkTreeNode 11 72 12 [4,1,0,0,3,6,7,11,8,2] [] [] t175697 = true := by
  dsimp only [t175697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202097_ok,t202098_ok,t202099_ok]
  decide +kernel
def t175696 : CertTree := (.branch false t202094 [(2,t202095),(7,t202096)])
theorem t175696_ok : checkTreeNode 11 72 12 [4,1,0,11,3,6,7,0,8,2] [] [] t175696 = true := by
  dsimp only [t175696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202094_ok,t202095_ok,t202096_ok]
  decide +kernel
def t175695 : CertTree := (.conflictDup 0 3 4 7)
theorem t175695_ok : checkTreeNode 11 72 12 [4,1,11,0,3,6,7,0,8,2] [] [] t175695 = true := by
  decide +kernel
def t175694 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t175694_ok : checkTreeNode 11 72 12 [4,1,0,0,3,6,7,0,8,2] [11] [] t175694 = true := by
  decide +kernel
def t175693 : CertTree := (.conflictDup 3 6 7 10)
theorem t175693_ok : checkTreeNode 11 72 12 [4,1,0,11,3,6,7,8,10,2] [] [] t175693 = true := by
  decide +kernel
def t175692 : CertTree := (.conflictDup 1 3 8 10)
theorem t175692_ok : checkTreeNode 11 72 12 [4,1,11,0,3,6,7,8,10,2] [] [] t175692 = true := by
  decide +kernel
def t175691 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t175691_ok : checkTreeNode 11 72 12 [4,1,0,0,3,6,7,8,10,2] [11] [] t175691 = true := by
  decide +kernel
def t175690 : CertTree := (.advance 8 10 t202093)
theorem t175690_ok : checkTreeNode 11 72 12 [4,1,0,8,3,6,7,0,10,2] [] [] t175690 = true := by
  dsimp only [t175690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202093_ok]
  decide +kernel
def t175689 : CertTree := (.branch false t202090 [(2,t202091),(6,t202092)])
theorem t175689_ok : checkTreeNode 11 72 12 [4,1,0,7,3,6,0,8,11,2] [] [] t175689 = true := by
  dsimp only [t175689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202090_ok,t202091_ok,t202092_ok]
  decide +kernel
def t175688 : CertTree := (.branch false t202087 [(2,t202088),(8,t202089)])
theorem t175688_ok : checkTreeNode 11 72 12 [4,1,0,7,3,6,11,8,0,2] [] [] t175688 = true := by
  dsimp only [t175688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202087_ok,t202088_ok,t202089_ok]
  decide +kernel
def t175687 : CertTree := (.conflictDup 0 3 3 6)
theorem t175687_ok : checkTreeNode 11 72 12 [4,1,11,7,3,6,0,8,0,2] [] [] t175687 = true := by
  decide +kernel
def t175686 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t175686_ok : checkTreeNode 11 72 12 [4,1,0,7,3,6,0,8,0,2] [11] [] t175686 = true := by
  decide +kernel
def t175685 : CertTree := (.branch false t202084 [(2,t202085),(7,t202086)])
theorem t175685_ok : checkTreeNode 11 72 12 [4,1,0,7,3,6,8,0,11,2] [] [] t175685 = true := by
  dsimp only [t175685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202084_ok,t202085_ok,t202086_ok]
  decide +kernel
def t175684 : CertTree := (.branch false t202081 [(2,t202082),(8,t202083)])
theorem t175684_ok : checkTreeNode 11 72 12 [4,1,0,7,3,6,8,11,0,2] [] [] t175684 = true := by
  dsimp only [t175684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202081_ok,t202082_ok,t202083_ok]
  decide +kernel
def t175683 : CertTree := (.conflictDup 0 3 3 6)
theorem t175683_ok : checkTreeNode 11 72 12 [4,1,11,7,3,6,8,0,0,2] [] [] t175683 = true := by
  decide +kernel
def t175682 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t175682_ok : checkTreeNode 11 72 12 [4,1,0,7,3,6,8,0,0,2] [11] [] t175682 = true := by
  decide +kernel
def t175681 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t175681_ok : checkTreeNode 11 72 12 [4,1,7,0,3,6,0,10,11,2] [] [] t175681 = true := by
  decide +kernel
def t175680 : CertTree := (.advance 0 3 t202080)
theorem t175680_ok : checkTreeNode 11 72 12 [4,1,7,0,3,6,11,10,0,2] [] [] t175680 = true := by
  dsimp only [t175680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202080_ok]
  decide +kernel
def t175679 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t175679_ok : checkTreeNode 11 72 12 [4,1,7,11,3,6,0,10,0,2] [] [] t175679 = true := by
  decide +kernel
def t175678 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t175678_ok : checkTreeNode 11 72 12 [4,1,7,0,3,6,0,10,0,2] [11] [] t175678 = true := by
  decide +kernel
def t175677 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t175677_ok : checkTreeNode 11 72 12 [4,1,7,0,3,6,10,0,11,2] [] [] t175677 = true := by
  decide +kernel
def t175676 : CertTree := (.advance 0 3 t202079)
theorem t175676_ok : checkTreeNode 11 72 12 [4,1,7,0,3,6,10,11,0,2] [] [] t175676 = true := by
  dsimp only [t175676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202079_ok]
  decide +kernel
def t175675 : CertTree := (.conflictDup 1 4 4 7)
theorem t175675_ok : checkTreeNode 11 72 12 [4,1,7,11,3,6,10,0,0,2] [] [] t175675 = true := by
  decide +kernel
def t175674 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t175674_ok : checkTreeNode 11 72 12 [4,1,7,0,3,6,10,0,0,2] [11] [] t175674 = true := by
  decide +kernel
def t175673 : CertTree := (.branch false t202076 [(2,t202077),(5,t202078)])
theorem t175673_ok : checkTreeNode 11 72 12 [4,1,0,6,3,0,11,7,8,2] [] [] t175673 = true := by
  dsimp only [t175673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202076_ok,t202077_ok,t202078_ok]
  decide +kernel
def t175672 : CertTree := (.branch false t202073 [(2,t202074),(6,t202075)])
theorem t175672_ok : checkTreeNode 11 72 12 [4,1,0,6,3,11,0,7,8,2] [] [] t175672 = true := by
  dsimp only [t175672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202073_ok,t202074_ok,t202075_ok]
  decide +kernel
def t175671 : CertTree := (.conflictDup 2 4 7 10)
theorem t175671_ok : checkTreeNode 11 72 12 [4,1,11,6,3,0,0,7,8,2] [] [] t175671 = true := by
  decide +kernel
def t175670 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t175670_ok : checkTreeNode 11 72 12 [4,1,0,6,3,0,0,7,8,2] [11] [] t175670 = true := by
  decide +kernel
def t175669 : CertTree := (.conflictDup 5 7 7 10)
theorem t175669_ok : checkTreeNode 11 72 12 [4,1,0,6,3,11,8,7,10,2] [] [] t175669 = true := by
  decide +kernel
def t175668 : CertTree := (.conflictDup 1 3 8 10)
theorem t175668_ok : checkTreeNode 11 72 12 [4,1,11,6,3,0,8,7,10,2] [] [] t175668 = true := by
  decide +kernel
def t175667 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t175667_ok : checkTreeNode 11 72 12 [4,1,0,6,3,0,8,7,10,2] [11] [] t175667 = true := by
  decide +kernel
def t175666 : CertTree := (.conflictDup 4 6 8 10)
theorem t175666_ok : checkTreeNode 11 72 12 [4,1,0,6,3,10,8,7,11,2] [] [] t175666 = true := by
  decide +kernel
def t175665 : CertTree := (.conflictDup 0 5 5 8)
theorem t175665_ok : checkTreeNode 11 72 12 [4,1,11,6,3,10,8,7,0,2] [] [] t175665 = true := by
  decide +kernel
def t175664 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175664_ok : checkTreeNode 11 72 12 [4,1,0,6,3,10,8,7,0,2] [11] [] t175664 = true := by
  decide +kernel
def t175663 : CertTree := (.branch false t202070 [(2,t202071),(5,t202072)])
theorem t175663_ok : checkTreeNode 11 72 12 [4,1,0,6,3,0,7,11,8,2] [] [] t175663 = true := by
  dsimp only [t175663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202070_ok,t202071_ok,t202072_ok]
  decide +kernel
def t175662 : CertTree := (.branch false t202067 [(2,t202068),(7,t202069)])
theorem t175662_ok : checkTreeNode 11 72 12 [4,1,0,6,3,11,7,0,8,2] [] [] t175662 = true := by
  dsimp only [t175662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202067_ok,t202068_ok,t202069_ok]
  decide +kernel
def t175661 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t175661_ok : checkTreeNode 11 72 12 [4,1,11,6,3,0,7,0,8,2] [] [] t175661 = true := by
  decide +kernel
def t175660 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t175660_ok : checkTreeNode 11 72 12 [4,1,0,6,3,0,7,0,8,2] [11] [] t175660 = true := by
  decide +kernel
def t175659 : CertTree := (.conflictDup 3 6 7 10)
theorem t175659_ok : checkTreeNode 11 72 12 [4,1,0,6,3,11,7,8,10,2] [] [] t175659 = true := by
  decide +kernel
def t175658 : CertTree := (.conflictDup 1 3 8 10)
theorem t175658_ok : checkTreeNode 11 72 12 [4,1,11,6,3,0,7,8,10,2] [] [] t175658 = true := by
  decide +kernel
def t175657 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t175657_ok : checkTreeNode 11 72 12 [4,1,0,6,3,0,7,8,10,2] [11] [] t175657 = true := by
  decide +kernel
def t175656 : CertTree := (.conflictDup 4 6 8 10)
theorem t175656_ok : checkTreeNode 11 72 12 [4,1,0,6,3,10,7,8,11,2] [] [] t175656 = true := by
  decide +kernel
def t175655 : CertTree := (.conflictDup 0 5 5 8)
theorem t175655_ok : checkTreeNode 11 72 12 [4,1,11,6,3,10,7,8,0,2] [] [] t175655 = true := by
  decide +kernel
def t175654 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175654_ok : checkTreeNode 11 72 12 [4,1,0,6,3,10,7,8,0,2] [11] [] t175654 = true := by
  decide +kernel
def t175653 : CertTree := (.advance 8 10 t202066)
theorem t175653_ok : checkTreeNode 11 72 12 [4,1,0,6,3,8,7,0,10,2] [] [] t175653 = true := by
  dsimp only [t175653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202066_ok]
  decide +kernel
def t175652 : CertTree := (.branch false t202063 [(2,t202064),(6,t202065)])
theorem t175652_ok : checkTreeNode 11 72 12 [4,1,0,6,3,7,0,8,11,2] [] [] t175652 = true := by
  dsimp only [t175652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202063_ok,t202064_ok,t202065_ok]
  decide +kernel
def t175651 : CertTree := (.branch false t202060 [(2,t202061),(8,t202062)])
theorem t175651_ok : checkTreeNode 11 72 12 [4,1,0,6,3,7,11,8,0,2] [] [] t175651 = true := by
  dsimp only [t175651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202060_ok,t202061_ok,t202062_ok]
  decide +kernel
def t175650 : CertTree := (.conflictDup 0 3 3 6)
theorem t175650_ok : checkTreeNode 11 72 12 [4,1,11,6,3,7,0,8,0,2] [] [] t175650 = true := by
  decide +kernel
def t175649 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839439c834518828c2)] [])
theorem t175649_ok : checkTreeNode 11 72 12 [4,1,0,6,3,7,0,8,0,2] [11] [] t175649 = true := by
  decide +kernel
def t175648 : CertTree := (.branch false t202057 [(2,t202058),(7,t202059)])
theorem t175648_ok : checkTreeNode 11 72 12 [4,1,0,6,3,7,8,0,11,2] [] [] t175648 = true := by
  dsimp only [t175648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202057_ok,t202058_ok,t202059_ok]
  decide +kernel
def t175647 : CertTree := (.branch false t202054 [(2,t202055),(8,t202056)])
theorem t175647_ok : checkTreeNode 11 72 12 [4,1,0,6,3,7,8,11,0,2] [] [] t175647 = true := by
  dsimp only [t175647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202054_ok,t202055_ok,t202056_ok]
  decide +kernel
def t175646 : CertTree := (.conflictDup 1 4 4 7)
theorem t175646_ok : checkTreeNode 11 72 12 [4,1,11,6,3,7,8,0,0,2] [] [] t175646 = true := by
  decide +kernel
def t175645 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t175645_ok : checkTreeNode 11 72 12 [4,1,0,6,3,7,8,0,0,2] [11] [] t175645 = true := by
  decide +kernel
def t141150 : CertTree := (.branch false t175701 [(2,t175702),(3,t175703),(6,t175704)])
theorem t141150_ok : checkTreeNode 11 72 11 [4,1,0,0,3,6,0,7,8,2] [] [] t141150 = true := by
  dsimp only [t141150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175701_ok,t175702_ok,t175703_ok,t175704_ok]
  decide +kernel
def t141149 : CertTree := (.conflictDup 4 7 7 9)
theorem t141149_ok : checkTreeNode 11 72 11 [4,1,0,0,3,6,8,7,10,2] [] [] t141149 = true := by
  decide +kernel
def t141148 : CertTree := (.branch false t175698 [(2,t175699),(8,t175700)])
theorem t141148_ok : checkTreeNode 11 72 11 [4,1,0,10,3,6,8,7,0,2] [] [] t141148 = true := by
  dsimp only [t141148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175698_ok,t175699_ok,t175700_ok]
  decide +kernel
def t141147 : CertTree := (.conflictDup 0 3 6 8)
theorem t141147_ok : checkTreeNode 11 72 11 [4,1,10,0,3,6,8,7,0,2] [] [] t141147 = true := by
  decide +kernel
def t141146 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141146_ok : checkTreeNode 11 72 11 [4,1,0,0,3,6,8,7,0,2] [10] [] t141146 = true := by
  decide +kernel
def t141145 : CertTree := (.conflictDup 3 6 7 9)
theorem t141145_ok : checkTreeNode 11 72 11 [4,1,0,8,3,6,0,7,10,2] [] [] t141145 = true := by
  decide +kernel
def t141144 : CertTree := (.conflictDup 3 6 6 8)
theorem t141144_ok : checkTreeNode 11 72 11 [4,1,0,8,3,6,10,7,0,2] [] [] t141144 = true := by
  decide +kernel
def t141143 : CertTree := (.conflictDup 1 3 3 5)
theorem t141143_ok : checkTreeNode 11 72 11 [4,1,10,8,3,6,0,7,0,2] [] [] t141143 = true := by
  decide +kernel
def t141142 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141142_ok : checkTreeNode 11 72 11 [4,1,0,8,3,6,0,7,0,2] [10] [] t141142 = true := by
  decide +kernel
def t141141 : CertTree := (.branch false t175694 [(2,t175695),(3,t175696),(7,t175697)])
theorem t141141_ok : checkTreeNode 11 72 11 [4,1,0,0,3,6,7,0,8,2] [] [] t141141 = true := by
  dsimp only [t141141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175694_ok,t175695_ok,t175696_ok,t175697_ok]
  decide +kernel
def t141140 : CertTree := (.branch false t175691 [(2,t175692),(3,t175693)])
theorem t141140_ok : checkTreeNode 11 72 11 [4,1,0,0,3,6,7,8,10,2] [] [] t141140 = true := by
  dsimp only [t141140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175691_ok,t175692_ok,t175693_ok]
  decide +kernel
def t141139 : CertTree := (.conflictDup 3 5 5 7)
theorem t141139_ok : checkTreeNode 11 72 11 [4,1,0,10,3,6,7,8,0,2] [] [] t141139 = true := by
  decide +kernel
def t141138 : CertTree := (.conflictDup 0 3 6 8)
theorem t141138_ok : checkTreeNode 11 72 11 [4,1,10,0,3,6,7,8,0,2] [] [] t141138 = true := by
  decide +kernel
def t141137 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141137_ok : checkTreeNode 11 72 11 [4,1,0,0,3,6,7,8,0,2] [10] [] t141137 = true := by
  decide +kernel
def t141136 : CertTree := (.advance 3 5 t175690)
theorem t141136_ok : checkTreeNode 11 72 11 [4,1,0,8,3,6,7,0,10,2] [] [] t141136 = true := by
  dsimp only [t141136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175690_ok]
  decide +kernel
def t141135 : CertTree := (.conflictDup 3 6 6 8)
theorem t141135_ok : checkTreeNode 11 72 11 [4,1,0,8,3,6,7,10,0,2] [] [] t141135 = true := by
  decide +kernel
def t141134 : CertTree := (.conflictDup 1 3 3 5)
theorem t141134_ok : checkTreeNode 11 72 11 [4,1,10,8,3,6,7,0,0,2] [] [] t141134 = true := by
  decide +kernel
def t141133 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141133_ok : checkTreeNode 11 72 11 [4,1,0,8,3,6,7,0,0,2] [10] [] t141133 = true := by
  decide +kernel
def t141132 : CertTree := (.branch false t175686 [(2,t175687),(6,t175688),(8,t175689)])
theorem t141132_ok : checkTreeNode 11 72 11 [4,1,0,7,3,6,0,8,0,2] [] [] t141132 = true := by
  dsimp only [t141132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175686_ok,t175687_ok,t175688_ok,t175689_ok]
  decide +kernel
def t141131 : CertTree := (.branch false t175682 [(2,t175683),(7,t175684),(8,t175685)])
theorem t141131_ok : checkTreeNode 11 72 11 [4,1,0,7,3,6,8,0,0,2] [] [] t141131 = true := by
  dsimp only [t141131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175682_ok,t175683_ok,t175684_ok,t175685_ok]
  decide +kernel
def t141130 : CertTree := (.conflictDup 0 3 8 10)
theorem t141130_ok : checkTreeNode 11 72 11 [4,1,7,0,3,6,0,0,10,2] [] [] t141130 = true := by
  decide +kernel
def t141129 : CertTree := (.branch false t175678 [(3,t175679),(6,t175680),(8,t175681)])
theorem t141129_ok : checkTreeNode 11 72 11 [4,1,7,0,3,6,0,10,0,2] [] [] t141129 = true := by
  dsimp only [t141129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175678_ok,t175679_ok,t175680_ok,t175681_ok]
  decide +kernel
def t141128 : CertTree := (.branch false t175674 [(3,t175675),(7,t175676),(8,t175677)])
theorem t141128_ok : checkTreeNode 11 72 11 [4,1,7,0,3,6,10,0,0,2] [] [] t141128 = true := by
  dsimp only [t141128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175674_ok,t175675_ok,t175676_ok,t175677_ok]
  decide +kernel
def t141127 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t141127_ok : checkTreeNode 11 72 11 [4,1,7,10,3,6,0,0,0,2] [] [] t141127 = true := by
  decide +kernel
def t141126 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t141126_ok : checkTreeNode 11 72 11 [4,1,7,0,3,6,0,0,0,2] [10] [] t141126 = true := by
  decide +kernel
def t141125 : CertTree := (.branch false t175670 [(2,t175671),(5,t175672),(6,t175673)])
theorem t141125_ok : checkTreeNode 11 72 11 [4,1,0,6,3,0,0,7,8,2] [] [] t141125 = true := by
  dsimp only [t141125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175670_ok,t175671_ok,t175672_ok,t175673_ok]
  decide +kernel
def t141124 : CertTree := (.branch false t175667 [(2,t175668),(5,t175669)])
theorem t141124_ok : checkTreeNode 11 72 11 [4,1,0,6,3,0,8,7,10,2] [] [] t141124 = true := by
  dsimp only [t141124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175667_ok,t175668_ok,t175669_ok]
  decide +kernel
def t141123 : CertTree := (.branch false t175664 [(2,t175665),(8,t175666)])
theorem t141123_ok : checkTreeNode 11 72 11 [4,1,0,6,3,10,8,7,0,2] [] [] t141123 = true := by
  dsimp only [t141123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175664_ok,t175665_ok,t175666_ok]
  decide +kernel
def t141122 : CertTree := (.conflictDup 0 3 6 8)
theorem t141122_ok : checkTreeNode 11 72 11 [4,1,10,6,3,0,8,7,0,2] [] [] t141122 = true := by
  decide +kernel
def t141121 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141121_ok : checkTreeNode 11 72 11 [4,1,0,6,3,0,8,7,0,2] [10] [] t141121 = true := by
  decide +kernel
def t141120 : CertTree := (.conflictDup 3 6 7 9)
theorem t141120_ok : checkTreeNode 11 72 11 [4,1,0,6,3,8,0,7,10,2] [] [] t141120 = true := by
  decide +kernel
def t141119 : CertTree := (.conflictDup 3 6 6 8)
theorem t141119_ok : checkTreeNode 11 72 11 [4,1,0,6,3,8,10,7,0,2] [] [] t141119 = true := by
  decide +kernel
def t141118 : CertTree := (.conflictDup 1 3 4 6)
theorem t141118_ok : checkTreeNode 11 72 11 [4,1,10,6,3,8,0,7,0,2] [] [] t141118 = true := by
  decide +kernel
def t141117 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141117_ok : checkTreeNode 11 72 11 [4,1,0,6,3,8,0,7,0,2] [10] [] t141117 = true := by
  decide +kernel
def t141116 : CertTree := (.branch false t175660 [(2,t175661),(5,t175662),(7,t175663)])
theorem t141116_ok : checkTreeNode 11 72 11 [4,1,0,6,3,0,7,0,8,2] [] [] t141116 = true := by
  dsimp only [t141116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175660_ok,t175661_ok,t175662_ok,t175663_ok]
  decide +kernel
def t141115 : CertTree := (.branch false t175657 [(2,t175658),(5,t175659)])
theorem t141115_ok : checkTreeNode 11 72 11 [4,1,0,6,3,0,7,8,10,2] [] [] t141115 = true := by
  dsimp only [t141115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175657_ok,t175658_ok,t175659_ok]
  decide +kernel
def t141114 : CertTree := (.branch false t175654 [(2,t175655),(8,t175656)])
theorem t141114_ok : checkTreeNode 11 72 11 [4,1,0,6,3,10,7,8,0,2] [] [] t141114 = true := by
  dsimp only [t141114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175654_ok,t175655_ok,t175656_ok]
  decide +kernel
def t141113 : CertTree := (.conflictDup 0 3 6 8)
theorem t141113_ok : checkTreeNode 11 72 11 [4,1,10,6,3,0,7,8,0,2] [] [] t141113 = true := by
  decide +kernel
def t141112 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141112_ok : checkTreeNode 11 72 11 [4,1,0,6,3,0,7,8,0,2] [10] [] t141112 = true := by
  decide +kernel
def t141111 : CertTree := (.advance 4 6 t175653)
theorem t141111_ok : checkTreeNode 11 72 11 [4,1,0,6,3,8,7,0,10,2] [] [] t141111 = true := by
  dsimp only [t141111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175653_ok]
  decide +kernel
def t141110 : CertTree := (.conflictDup 3 6 6 8)
theorem t141110_ok : checkTreeNode 11 72 11 [4,1,0,6,3,8,7,10,0,2] [] [] t141110 = true := by
  decide +kernel
def t141109 : CertTree := (.conflictDup 0 3 5 7)
theorem t141109_ok : checkTreeNode 11 72 11 [4,1,10,6,3,8,7,0,0,2] [] [] t141109 = true := by
  decide +kernel
def t141108 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141108_ok : checkTreeNode 11 72 11 [4,1,0,6,3,8,7,0,0,2] [10] [] t141108 = true := by
  decide +kernel
def t141107 : CertTree := (.branch false t175649 [(2,t175650),(6,t175651),(8,t175652)])
theorem t141107_ok : checkTreeNode 11 72 11 [4,1,0,6,3,7,0,8,0,2] [] [] t141107 = true := by
  dsimp only [t141107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175649_ok,t175650_ok,t175651_ok,t175652_ok]
  decide +kernel
def t141106 : CertTree := (.branch false t175645 [(2,t175646),(7,t175647),(8,t175648)])
theorem t141106_ok : checkTreeNode 11 72 11 [4,1,0,6,3,7,8,0,0,2] [] [] t141106 = true := by
  dsimp only [t141106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175645_ok,t175646_ok,t175647_ok,t175648_ok]
  decide +kernel
def t101772 : CertTree := (.advance 8 10 t141150)
theorem t101772_ok : checkTreeNode 11 72 10 [4,1,0,0,3,6,0,7,8,2] [] [] t101772 = true := by
  dsimp only [t101772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141150_ok]
  decide +kernel
def t101771 : CertTree := (.branch false t141146 [(2,t141147),(3,t141148),(8,t141149)])
theorem t101771_ok : checkTreeNode 11 72 10 [4,1,0,0,3,6,8,7,0,2] [] [] t101771 = true := by
  dsimp only [t101771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141146_ok,t141147_ok,t141148_ok,t141149_ok]
  decide +kernel
def t101770 : CertTree := (.branch false t141142 [(2,t141143),(6,t141144),(8,t141145)])
theorem t101770_ok : checkTreeNode 11 72 10 [4,1,0,8,3,6,0,7,0,2] [] [] t101770 = true := by
  dsimp only [t101770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141142_ok,t141143_ok,t141144_ok,t141145_ok]
  decide +kernel
def t101769 : CertTree := (.advance 8 10 t141141)
theorem t101769_ok : checkTreeNode 11 72 10 [4,1,0,0,3,6,7,0,8,2] [] [] t101769 = true := by
  dsimp only [t101769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141141_ok]
  decide +kernel
def t101768 : CertTree := (.branch false t141137 [(2,t141138),(3,t141139),(8,t141140)])
theorem t101768_ok : checkTreeNode 11 72 10 [4,1,0,0,3,6,7,8,0,2] [] [] t101768 = true := by
  dsimp only [t101768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141137_ok,t141138_ok,t141139_ok,t141140_ok]
  decide +kernel
def t101767 : CertTree := (.branch false t141133 [(2,t141134),(7,t141135),(8,t141136)])
theorem t101767_ok : checkTreeNode 11 72 10 [4,1,0,8,3,6,7,0,0,2] [] [] t101767 = true := by
  dsimp only [t101767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141133_ok,t141134_ok,t141135_ok,t141136_ok]
  decide +kernel
def t101766 : CertTree := (.advance 3 5 t141132)
theorem t101766_ok : checkTreeNode 11 72 10 [4,1,0,7,3,6,0,8,0,2] [] [] t101766 = true := by
  dsimp only [t101766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141132_ok]
  decide +kernel
def t101765 : CertTree := (.advance 3 5 t141131)
theorem t101765_ok : checkTreeNode 11 72 10 [4,1,0,7,3,6,8,0,0,2] [] [] t101765 = true := by
  dsimp only [t101765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141131_ok]
  decide +kernel
def t101764 : CertTree := (.branch false t141126 [(3,t141127),(6,t141128),(7,t141129),(8,t141130)])
theorem t101764_ok : checkTreeNode 11 72 10 [4,1,7,0,3,6,0,0,0,2] [] [] t101764 = true := by
  dsimp only [t101764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141126_ok,t141127_ok,t141128_ok,t141129_ok,t141130_ok]
  decide +kernel
def t101763 : CertTree := (.advance 8 10 t141125)
theorem t101763_ok : checkTreeNode 11 72 10 [4,1,0,6,3,0,0,7,8,2] [] [] t101763 = true := by
  dsimp only [t101763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141125_ok]
  decide +kernel
def t101762 : CertTree := (.branch false t141121 [(2,t141122),(5,t141123),(8,t141124)])
theorem t101762_ok : checkTreeNode 11 72 10 [4,1,0,6,3,0,8,7,0,2] [] [] t101762 = true := by
  dsimp only [t101762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141121_ok,t141122_ok,t141123_ok,t141124_ok]
  decide +kernel
def t101761 : CertTree := (.branch false t141117 [(2,t141118),(6,t141119),(8,t141120)])
theorem t101761_ok : checkTreeNode 11 72 10 [4,1,0,6,3,8,0,7,0,2] [] [] t101761 = true := by
  dsimp only [t101761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141117_ok,t141118_ok,t141119_ok,t141120_ok]
  decide +kernel
def t101760 : CertTree := (.advance 8 10 t141116)
theorem t101760_ok : checkTreeNode 11 72 10 [4,1,0,6,3,0,7,0,8,2] [] [] t101760 = true := by
  dsimp only [t101760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141116_ok]
  decide +kernel
def t101759 : CertTree := (.branch false t141112 [(2,t141113),(5,t141114),(8,t141115)])
theorem t101759_ok : checkTreeNode 11 72 10 [4,1,0,6,3,0,7,8,0,2] [] [] t101759 = true := by
  dsimp only [t101759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141112_ok,t141113_ok,t141114_ok,t141115_ok]
  decide +kernel
def t101758 : CertTree := (.branch false t141108 [(2,t141109),(7,t141110),(8,t141111)])
theorem t101758_ok : checkTreeNode 11 72 10 [4,1,0,6,3,8,7,0,0,2] [] [] t101758 = true := by
  dsimp only [t101758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141108_ok,t141109_ok,t141110_ok,t141111_ok]
  decide +kernel
def t101757 : CertTree := (.advance 4 6 t141107)
theorem t101757_ok : checkTreeNode 11 72 10 [4,1,0,6,3,7,0,8,0,2] [] [] t101757 = true := by
  dsimp only [t101757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141107_ok]
  decide +kernel
def t101756 : CertTree := (.advance 4 6 t141106)
theorem t101756_ok : checkTreeNode 11 72 10 [4,1,0,6,3,7,8,0,0,2] [] [] t101756 = true := by
  dsimp only [t101756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141106_ok]
  decide +kernel
def t62850 : CertTree := (.advance 4 6 t101772)
theorem t62850_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,0,7,8,2] [] [] t62850 = true := by
  dsimp only [t62850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101772_ok]
  decide +kernel
def t62849 : CertTree := (.advance 4 6 t101771)
theorem t62849_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,8,7,0,2] [] [] t62849 = true := by
  dsimp only [t62849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101771_ok]
  decide +kernel
def t62848 : CertTree := (.advance 4 6 t101770)
theorem t62848_ok : checkTreeNode 11 72 9 [4,1,0,8,3,6,0,7,0,2] [] [] t62848 = true := by
  dsimp only [t62848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101770_ok]
  decide +kernel
def t62847 : CertTree := (.conflictDup 1 3 4 6)
theorem t62847_ok : checkTreeNode 11 72 9 [4,1,8,0,3,6,0,7,0,2] [] [] t62847 = true := by
  decide +kernel
def t62846 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t62846_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,0,7,0,2] [8] [] t62846 = true := by
  decide +kernel
def t62845 : CertTree := (.advance 4 6 t101769)
theorem t62845_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,7,0,8,2] [] [] t62845 = true := by
  dsimp only [t62845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101769_ok]
  decide +kernel
def t62844 : CertTree := (.advance 4 6 t101768)
theorem t62844_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,7,8,0,2] [] [] t62844 = true := by
  dsimp only [t62844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101768_ok]
  decide +kernel
def t62843 : CertTree := (.advance 4 6 t101767)
theorem t62843_ok : checkTreeNode 11 72 9 [4,1,0,8,3,6,7,0,0,2] [] [] t62843 = true := by
  dsimp only [t62843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101767_ok]
  decide +kernel
def t62842 : CertTree := (.conflictDup 0 3 5 7)
theorem t62842_ok : checkTreeNode 11 72 9 [4,1,8,0,3,6,7,0,0,2] [] [] t62842 = true := by
  decide +kernel
def t62841 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t62841_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,7,0,0,2] [8] [] t62841 = true := by
  decide +kernel
def t62840 : CertTree := (.conflictDup 3 5 8 10)
theorem t62840_ok : checkTreeNode 11 72 9 [4,1,0,7,3,6,0,0,8,2] [] [] t62840 = true := by
  decide +kernel
def t62839 : CertTree := (.advance 4 6 t101766)
theorem t62839_ok : checkTreeNode 11 72 9 [4,1,0,7,3,6,0,8,0,2] [] [] t62839 = true := by
  dsimp only [t62839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101766_ok]
  decide +kernel
def t62838 : CertTree := (.advance 4 6 t101765)
theorem t62838_ok : checkTreeNode 11 72 9 [4,1,0,7,3,6,8,0,0,2] [] [] t62838 = true := by
  dsimp only [t62838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101765_ok]
  decide +kernel
def t62837 : CertTree := (.conflictDup 1 3 4 6)
theorem t62837_ok : checkTreeNode 11 72 9 [4,1,8,7,3,6,0,0,0,2] [] [] t62837 = true := by
  decide +kernel
def t62836 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t62836_ok : checkTreeNode 11 72 9 [4,1,0,7,3,6,0,0,0,2] [8] [] t62836 = true := by
  decide +kernel
def t62835 : CertTree := (.advance 4 6 t101764)
theorem t62835_ok : checkTreeNode 11 72 9 [4,1,7,0,3,6,0,0,0,2] [] [] t62835 = true := by
  dsimp only [t62835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101764_ok]
  decide +kernel
def t62834 : CertTree := (.advance 3 5 t101763)
theorem t62834_ok : checkTreeNode 11 72 9 [4,1,0,6,3,0,0,7,8,2] [] [] t62834 = true := by
  dsimp only [t62834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101763_ok]
  decide +kernel
def t62833 : CertTree := (.advance 3 5 t101762)
theorem t62833_ok : checkTreeNode 11 72 9 [4,1,0,6,3,0,8,7,0,2] [] [] t62833 = true := by
  dsimp only [t62833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101762_ok]
  decide +kernel
def t62832 : CertTree := (.advance 3 5 t101761)
theorem t62832_ok : checkTreeNode 11 72 9 [4,1,0,6,3,8,0,7,0,2] [] [] t62832 = true := by
  dsimp only [t62832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101761_ok]
  decide +kernel
def t62831 : CertTree := (.conflictDup 1 3 3 5)
theorem t62831_ok : checkTreeNode 11 72 9 [4,1,8,6,3,0,0,7,0,2] [] [] t62831 = true := by
  decide +kernel
def t62830 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t62830_ok : checkTreeNode 11 72 9 [4,1,0,6,3,0,0,7,0,2] [8] [] t62830 = true := by
  decide +kernel
def t62829 : CertTree := (.advance 3 5 t101760)
theorem t62829_ok : checkTreeNode 11 72 9 [4,1,0,6,3,0,7,0,8,2] [] [] t62829 = true := by
  dsimp only [t62829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101760_ok]
  decide +kernel
def t62828 : CertTree := (.advance 3 5 t101759)
theorem t62828_ok : checkTreeNode 11 72 9 [4,1,0,6,3,0,7,8,0,2] [] [] t62828 = true := by
  dsimp only [t62828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101759_ok]
  decide +kernel
def t62827 : CertTree := (.advance 3 5 t101758)
theorem t62827_ok : checkTreeNode 11 72 9 [4,1,0,6,3,8,7,0,0,2] [] [] t62827 = true := by
  dsimp only [t62827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101758_ok]
  decide +kernel
def t62826 : CertTree := (.conflictDup 1 3 3 5)
theorem t62826_ok : checkTreeNode 11 72 9 [4,1,8,6,3,0,7,0,0,2] [] [] t62826 = true := by
  decide +kernel
def t62825 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62825_ok : checkTreeNode 11 72 9 [4,1,0,6,3,0,7,0,0,2] [8] [] t62825 = true := by
  decide +kernel
def t62824 : CertTree := (.conflictDup 4 6 8 10)
theorem t62824_ok : checkTreeNode 11 72 9 [4,1,0,6,3,7,0,0,8,2] [] [] t62824 = true := by
  decide +kernel
def t62823 : CertTree := (.advance 3 5 t101757)
theorem t62823_ok : checkTreeNode 11 72 9 [4,1,0,6,3,7,0,8,0,2] [] [] t62823 = true := by
  dsimp only [t62823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101757_ok]
  decide +kernel
def t62822 : CertTree := (.advance 3 5 t101756)
theorem t62822_ok : checkTreeNode 11 72 9 [4,1,0,6,3,7,8,0,0,2] [] [] t62822 = true := by
  dsimp only [t62822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101756_ok]
  decide +kernel
def t62821 : CertTree := (.conflictDup 1 3 3 5)
theorem t62821_ok : checkTreeNode 11 72 9 [4,1,8,6,3,7,0,0,0,2] [] [] t62821 = true := by
  decide +kernel
def t62820 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t62820_ok : checkTreeNode 11 72 9 [4,1,0,6,3,7,0,0,0,2] [8] [] t62820 = true := by
  decide +kernel
def t32075 : CertTree := (.conflictDup 4 6 8 10)
theorem t32075_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,0,7,2] [] [] t32075 = true := by
  decide +kernel
def t32074 : CertTree := (.branch false t62846 [(2,t62847),(3,t62848),(6,t62849),(8,t62850)])
theorem t32074_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,7,0,2] [] [] t32074 = true := by
  dsimp only [t32074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62846_ok,t62847_ok,t62848_ok,t62849_ok,t62850_ok]
  decide +kernel
def t32073 : CertTree := (.branch false t62841 [(2,t62842),(3,t62843),(7,t62844),(8,t62845)])
theorem t32073_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,7,0,0,2] [] [] t32073 = true := by
  dsimp only [t32073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62841_ok,t62842_ok,t62843_ok,t62844_ok,t62845_ok]
  decide +kernel
def t32072 : CertTree := (.branch false t62836 [(2,t62837),(6,t62838),(7,t62839),(8,t62840)])
theorem t32072_ok : checkTreeNode 11 72 8 [4,1,0,7,3,6,0,0,0,2] [] [] t32072 = true := by
  dsimp only [t32072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62836_ok,t62837_ok,t62838_ok,t62839_ok,t62840_ok]
  decide +kernel
def t32071 : CertTree := (.advance 1 3 t62835)
theorem t32071_ok : checkTreeNode 11 72 8 [4,1,7,0,3,6,0,0,0,2] [] [] t32071 = true := by
  dsimp only [t32071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62835_ok]
  decide +kernel
def t32070 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t32070_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,0,0,2] [7] [] t32070 = true := by
  decide +kernel
def t32069 : CertTree := (.conflictDup 3 5 8 10)
theorem t32069_ok : checkTreeNode 11 72 8 [4,1,0,6,3,0,0,0,7,2] [] [] t32069 = true := by
  decide +kernel
def t32068 : CertTree := (.branch false t62830 [(2,t62831),(5,t62832),(6,t62833),(8,t62834)])
theorem t32068_ok : checkTreeNode 11 72 8 [4,1,0,6,3,0,0,7,0,2] [] [] t32068 = true := by
  dsimp only [t32068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62830_ok,t62831_ok,t62832_ok,t62833_ok,t62834_ok]
  decide +kernel
def t32067 : CertTree := (.branch false t62825 [(2,t62826),(5,t62827),(7,t62828),(8,t62829)])
theorem t32067_ok : checkTreeNode 11 72 8 [4,1,0,6,3,0,7,0,0,2] [] [] t32067 = true := by
  dsimp only [t32067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62825_ok,t62826_ok,t62827_ok,t62828_ok,t62829_ok]
  decide +kernel
def t32066 : CertTree := (.branch false t62820 [(2,t62821),(6,t62822),(7,t62823),(8,t62824)])
theorem t32066_ok : checkTreeNode 11 72 8 [4,1,0,6,3,7,0,0,0,2] [] [] t32066 = true := by
  dsimp only [t32066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62820_ok,t62821_ok,t62822_ok,t62823_ok,t62824_ok]
  decide +kernel
def t32065 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t32065_ok : checkTreeNode 11 72 8 [4,1,7,6,3,0,0,0,0,2] [] [] t32065 = true := by
  decide +kernel
def t32064 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t32064_ok : checkTreeNode 11 72 8 [4,1,0,6,3,0,0,0,0,2] [7] [] t32064 = true := by
  decide +kernel
def t13483 : CertTree := (.branch false t32070 [(2,t32071),(3,t32072),(6,t32073),(7,t32074),(8,t32075)])
theorem t13483_ok : checkTreeNode 11 72 7 [4,1,0,0,3,6,0,0,0,2] [] [] t13483 = true := by
  dsimp only [t13483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32070_ok,t32071_ok,t32072_ok,t32073_ok,t32074_ok,t32075_ok]
  decide +kernel
def t13482 : CertTree := (.branch false t32064 [(2,t32065),(5,t32066),(6,t32067),(7,t32068),(8,t32069)])
theorem t13482_ok : checkTreeNode 11 72 7 [4,1,0,6,3,0,0,0,0,2] [] [] t13482 = true := by
  dsimp only [t13482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32064_ok,t32065_ok,t32066_ok,t32067_ok,t32068_ok,t32069_ok]
  decide +kernel
end Pure11L72
