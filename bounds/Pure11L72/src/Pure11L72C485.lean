import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230054 : CertTree := (.conflictDup 1 4 7 10)
theorem t230054_ok : checkTreeNode 11 72 18 [1,10,12,3,4,9,5,17,6,2] [] [] t230054 = true := by
  decide +kernel
def t230053 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230053_ok : checkTreeNode 11 72 18 [1,10,12,3,4,9,5,0,6,2] [17] [] t230053 = true := by
  decide +kernel
def t229120 : CertTree := (.branch false t230053 [(7,t230054)])
theorem t229120_ok : checkTreeNode 11 72 17 [1,10,12,3,4,9,5,0,6,2] [] [] t229120 = true := by
  dsimp only [t229120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230053_ok,t230054_ok]
  decide +kernel
def t226968 : CertTree := (.advance 3 6 t229120)
theorem t226968_ok : checkTreeNode 11 72 16 [1,10,12,3,4,9,5,0,6,2] [] [] t226968 = true := by
  dsimp only [t226968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229120_ok]
  decide +kernel
def t222838 : CertTree := (.advance 2 4 t226968)
theorem t222838_ok : checkTreeNode 11 72 15 [1,10,12,3,4,9,5,0,6,2] [] [] t222838 = true := by
  dsimp only [t222838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226968_ok]
  decide +kernel
def t213179 : CertTree := (.advance 5 7 t222838)
theorem t213179_ok : checkTreeNode 11 72 14 [1,10,12,3,4,9,5,0,6,2] [] [] t213179 = true := by
  dsimp only [t213179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222838_ok]
  decide +kernel
def t213178 : CertTree := (.conflictDup 1 3 7 9)
theorem t213178_ok : checkTreeNode 11 72 14 [1,10,9,3,4,0,5,13,6,2] [] [] t213178 = true := by
  decide +kernel
def t213177 : CertTree := (.conflictDup 1 4 4 7)
theorem t213177_ok : checkTreeNode 11 72 14 [1,10,9,3,4,13,5,0,6,2] [] [] t213177 = true := by
  decide +kernel
def t213176 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t213176_ok : checkTreeNode 11 72 14 [1,10,9,3,4,0,5,0,6,2] [13] [] t213176 = true := by
  decide +kernel
def t213175 : CertTree := (.conflictDup 5 7 7 10)
theorem t213175_ok : checkTreeNode 11 72 14 [1,8,0,3,4,13,5,6,10,2] [] [] t213175 = true := by
  decide +kernel
def t213174 : CertTree := (.conflictDup 2 4 7 9)
theorem t213174_ok : checkTreeNode 11 72 14 [1,8,13,3,4,0,5,6,10,2] [] [] t213174 = true := by
  decide +kernel
def t213173 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t213173_ok : checkTreeNode 11 72 14 [1,8,0,3,4,0,5,6,10,2] [13] [] t213173 = true := by
  decide +kernel
def t213172 : CertTree := (.conflictDup 0 3 7 10)
theorem t213172_ok : checkTreeNode 11 72 14 [1,5,13,3,4,11,12,9,8,2] [] [] t213172 = true := by
  decide +kernel
def t213171 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t213171_ok : checkTreeNode 11 72 14 [1,5,0,3,4,11,12,9,8,2] [13] [] t213171 = true := by
  decide +kernel
def t213170 : CertTree := (.conflictDup 1 4 7 9)
theorem t213170_ok : checkTreeNode 11 72 14 [1,5,13,3,4,10,8,12,9,2] [] [] t213170 = true := by
  decide +kernel
def t213169 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t213169_ok : checkTreeNode 11 72 14 [1,5,0,3,4,10,8,12,9,2] [13] [] t213169 = true := by
  decide +kernel
def t213168 : CertTree := (.conflictDup 5 7 7 10)
theorem t213168_ok : checkTreeNode 11 72 14 [1,5,0,3,4,8,13,10,9,2] [] [] t213168 = true := by
  decide +kernel
def t213167 : CertTree := (.conflictDup 1 4 7 10)
theorem t213167_ok : checkTreeNode 11 72 14 [1,5,13,3,4,8,0,10,9,2] [] [] t213167 = true := by
  decide +kernel
def t213166 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t213166_ok : checkTreeNode 11 72 14 [1,5,0,3,4,8,0,10,9,2] [13] [] t213166 = true := by
  decide +kernel
def t213165 : CertTree := (.conflictDup 4 7 7 9)
theorem t213165_ok : checkTreeNode 11 72 14 [1,5,0,3,4,8,10,13,9,2] [] [] t213165 = true := by
  decide +kernel
def t213164 : CertTree := (.conflictDup 1 3 5 7)
theorem t213164_ok : checkTreeNode 11 72 14 [1,5,13,3,4,8,10,0,9,2] [] [] t213164 = true := by
  decide +kernel
def t213163 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213163_ok : checkTreeNode 11 72 14 [1,5,0,3,4,8,10,0,9,2] [13] [] t213163 = true := by
  decide +kernel
def t194153 : CertTree := (.conflictDup 5 7 7 10)
theorem t194153_ok : checkTreeNode 11 72 13 [1,10,0,3,4,12,5,9,6,2] [] [] t194153 = true := by
  decide +kernel
def t194152 : CertTree := (.conflictDup 2 4 7 9)
theorem t194152_ok : checkTreeNode 11 72 13 [1,10,12,3,4,0,5,9,6,2] [] [] t194152 = true := by
  decide +kernel
def t194151 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t194151_ok : checkTreeNode 11 72 13 [1,10,0,3,4,0,5,9,6,2] [12] [] t194151 = true := by
  decide +kernel
def t194150 : CertTree := (.conflictDup 4 7 7 9)
theorem t194150_ok : checkTreeNode 11 72 13 [1,10,0,3,4,9,5,12,6,2] [] [] t194150 = true := by
  decide +kernel
def t194149 : CertTree := (.advance 4 6 t213179)
theorem t194149_ok : checkTreeNode 11 72 13 [1,10,12,3,4,9,5,0,6,2] [] [] t194149 = true := by
  dsimp only [t194149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213179_ok]
  decide +kernel
def t194148 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t194148_ok : checkTreeNode 11 72 13 [1,10,0,3,4,9,5,0,6,2] [12] [] t194148 = true := by
  decide +kernel
def t194147 : CertTree := (.branch false t213176 [(5,t213177),(7,t213178)])
theorem t194147_ok : checkTreeNode 11 72 13 [1,10,9,3,4,0,5,0,6,2] [] [] t194147 = true := by
  dsimp only [t194147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213176_ok,t213177_ok,t213178_ok]
  decide +kernel
def t194146 : CertTree := (.conflictDup 3 6 7 10)
theorem t194146_ok : checkTreeNode 11 72 13 [1,9,0,3,4,12,5,11,6,2] [] [] t194146 = true := by
  decide +kernel
def t194145 : CertTree := (.conflictDup 2 5 7 10)
theorem t194145_ok : checkTreeNode 11 72 13 [1,9,12,3,4,0,5,11,6,2] [] [] t194145 = true := by
  decide +kernel
def t194144 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194144_ok : checkTreeNode 11 72 13 [1,9,0,3,4,0,5,11,6,2] [12] [] t194144 = true := by
  decide +kernel
def t194143 : CertTree := (.conflictDup 4 7 7 10)
theorem t194143_ok : checkTreeNode 11 72 13 [1,9,0,3,4,11,5,12,6,2] [] [] t194143 = true := by
  decide +kernel
def t194142 : CertTree := (.conflictDup 2 4 4 6)
theorem t194142_ok : checkTreeNode 11 72 13 [1,9,12,3,4,11,5,0,6,2] [] [] t194142 = true := by
  decide +kernel
def t194141 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t194141_ok : checkTreeNode 11 72 13 [1,9,0,3,4,11,5,0,6,2] [12] [] t194141 = true := by
  decide +kernel
def t194140 : CertTree := (.conflictDup 1 3 7 10)
theorem t194140_ok : checkTreeNode 11 72 13 [1,9,11,3,4,0,5,12,6,2] [] [] t194140 = true := by
  decide +kernel
def t194139 : CertTree := (.conflictDup 0 3 4 7)
theorem t194139_ok : checkTreeNode 11 72 13 [1,9,11,3,4,12,5,0,6,2] [] [] t194139 = true := by
  decide +kernel
def t194138 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t194138_ok : checkTreeNode 11 72 13 [1,9,11,3,4,0,5,0,6,2] [12] [] t194138 = true := by
  decide +kernel
def t194137 : CertTree := (.branch false t213173 [(2,t213174),(5,t213175)])
theorem t194137_ok : checkTreeNode 11 72 13 [1,8,0,3,4,0,5,6,10,2] [] [] t194137 = true := by
  dsimp only [t194137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213173_ok,t213174_ok,t213175_ok]
  decide +kernel
def t194136 : CertTree := (.conflictDup 4 6 8 10)
theorem t194136_ok : checkTreeNode 11 72 13 [1,8,0,3,4,10,5,6,12,2] [] [] t194136 = true := by
  decide +kernel
def t194135 : CertTree := (.conflictDup 0 3 5 8)
theorem t194135_ok : checkTreeNode 11 72 13 [1,8,12,3,4,10,5,6,0,2] [] [] t194135 = true := by
  decide +kernel
def t194134 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194134_ok : checkTreeNode 11 72 13 [1,8,0,3,4,10,5,6,0,2] [12] [] t194134 = true := by
  decide +kernel
def t194133 : CertTree := (.conflictDup 3 6 7 10)
theorem t194133_ok : checkTreeNode 11 72 13 [1,5,0,3,4,12,11,9,8,2] [] [] t194133 = true := by
  decide +kernel
def t194132 : CertTree := (.conflictDup 2 5 7 10)
theorem t194132_ok : checkTreeNode 11 72 13 [1,5,12,3,4,0,11,9,8,2] [] [] t194132 = true := by
  decide +kernel
def t194131 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194131_ok : checkTreeNode 11 72 13 [1,5,0,3,4,0,11,9,8,2] [12] [] t194131 = true := by
  decide +kernel
def t194130 : CertTree := (.branch false t213171 [(2,t213172)])
theorem t194130_ok : checkTreeNode 11 72 13 [1,5,0,3,4,11,12,9,8,2] [] [] t194130 = true := by
  dsimp only [t194130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213171_ok,t213172_ok]
  decide +kernel
def t194129 : CertTree := (.conflictDup 2 5 7 10)
theorem t194129_ok : checkTreeNode 11 72 13 [1,5,12,3,4,11,0,9,8,2] [] [] t194129 = true := by
  decide +kernel
def t194128 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t194128_ok : checkTreeNode 11 72 13 [1,5,0,3,4,11,0,9,8,2] [12] [] t194128 = true := by
  decide +kernel
def t194127 : CertTree := (.conflictDup 5 7 7 10)
theorem t194127_ok : checkTreeNode 11 72 13 [1,5,0,3,4,12,9,11,8,2] [] [] t194127 = true := by
  decide +kernel
def t194126 : CertTree := (.conflictDup 0 4 7 10)
theorem t194126_ok : checkTreeNode 11 72 13 [1,5,12,3,4,0,9,11,8,2] [] [] t194126 = true := by
  decide +kernel
def t194125 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194125_ok : checkTreeNode 11 72 13 [1,5,0,3,4,0,9,11,8,2] [12] [] t194125 = true := by
  decide +kernel
def t194124 : CertTree := (.conflictDup 5 7 7 9)
theorem t194124_ok : checkTreeNode 11 72 13 [1,5,0,3,4,11,9,12,8,2] [] [] t194124 = true := by
  decide +kernel
def t194123 : CertTree := (.conflictDup 1 4 5 7)
theorem t194123_ok : checkTreeNode 11 72 13 [1,5,12,3,4,11,9,0,8,2] [] [] t194123 = true := by
  decide +kernel
def t194122 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t194122_ok : checkTreeNode 11 72 13 [1,5,0,3,4,11,9,0,8,2] [12] [] t194122 = true := by
  decide +kernel
def t194121 : CertTree := (.conflictDup 5 7 7 10)
theorem t194121_ok : checkTreeNode 11 72 13 [1,5,0,3,4,9,12,11,8,2] [] [] t194121 = true := by
  decide +kernel
def t194120 : CertTree := (.conflictDup 0 4 7 10)
theorem t194120_ok : checkTreeNode 11 72 13 [1,5,12,3,4,9,0,11,8,2] [] [] t194120 = true := by
  decide +kernel
def t194119 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t194119_ok : checkTreeNode 11 72 13 [1,5,0,3,4,9,0,11,8,2] [12] [] t194119 = true := by
  decide +kernel
def t194118 : CertTree := (.conflictDup 5 7 7 9)
theorem t194118_ok : checkTreeNode 11 72 13 [1,5,0,3,4,9,11,12,8,2] [] [] t194118 = true := by
  decide +kernel
def t194117 : CertTree := (.conflictDup 1 4 5 7)
theorem t194117_ok : checkTreeNode 11 72 13 [1,5,12,3,4,9,11,0,8,2] [] [] t194117 = true := by
  decide +kernel
def t194116 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t194116_ok : checkTreeNode 11 72 13 [1,5,0,3,4,9,11,0,8,2] [12] [] t194116 = true := by
  decide +kernel
def t194115 : CertTree := (.conflictDup 3 6 7 10)
theorem t194115_ok : checkTreeNode 11 72 13 [1,5,0,3,4,12,10,8,9,2] [] [] t194115 = true := by
  decide +kernel
def t194114 : CertTree := (.conflictDup 2 5 7 10)
theorem t194114_ok : checkTreeNode 11 72 13 [1,5,12,3,4,0,10,8,9,2] [] [] t194114 = true := by
  decide +kernel
def t194113 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194113_ok : checkTreeNode 11 72 13 [1,5,0,3,4,0,10,8,9,2] [12] [] t194113 = true := by
  decide +kernel
def t194112 : CertTree := (.conflictDup 3 6 7 9)
theorem t194112_ok : checkTreeNode 11 72 13 [1,5,0,3,4,12,8,10,9,2] [] [] t194112 = true := by
  decide +kernel
def t194111 : CertTree := (.conflictDup 0 4 7 10)
theorem t194111_ok : checkTreeNode 11 72 13 [1,5,12,3,4,0,8,10,9,2] [] [] t194111 = true := by
  decide +kernel
def t194110 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194110_ok : checkTreeNode 11 72 13 [1,5,0,3,4,0,8,10,9,2] [12] [] t194110 = true := by
  decide +kernel
def t194109 : CertTree := (.branch false t213169 [(2,t213170)])
theorem t194109_ok : checkTreeNode 11 72 13 [1,5,0,3,4,10,8,12,9,2] [] [] t194109 = true := by
  dsimp only [t194109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213169_ok,t213170_ok]
  decide +kernel
def t194108 : CertTree := (.conflictDup 0 3 5 7)
theorem t194108_ok : checkTreeNode 11 72 13 [1,5,12,3,4,10,8,0,9,2] [] [] t194108 = true := by
  decide +kernel
def t194107 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t194107_ok : checkTreeNode 11 72 13 [1,5,0,3,4,10,8,0,9,2] [12] [] t194107 = true := by
  decide +kernel
def t194106 : CertTree := (.branch false t213166 [(2,t213167),(6,t213168)])
theorem t194106_ok : checkTreeNode 11 72 13 [1,5,0,3,4,8,0,10,9,2] [] [] t194106 = true := by
  dsimp only [t194106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213166_ok,t213167_ok,t213168_ok]
  decide +kernel
def t194105 : CertTree := (.branch false t213163 [(2,t213164),(7,t213165)])
theorem t194105_ok : checkTreeNode 11 72 13 [1,5,0,3,4,8,10,0,9,2] [] [] t194105 = true := by
  dsimp only [t194105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213163_ok,t213164_ok,t213165_ok]
  decide +kernel
def t165250 : CertTree := (.branch false t194151 [(2,t194152),(5,t194153)])
theorem t165250_ok : checkTreeNode 11 72 12 [1,10,0,3,4,0,5,9,6,2] [] [] t165250 = true := by
  dsimp only [t165250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194151_ok,t194152_ok,t194153_ok]
  decide +kernel
def t165249 : CertTree := (.branch false t194148 [(2,t194149),(7,t194150)])
theorem t165249_ok : checkTreeNode 11 72 12 [1,10,0,3,4,9,5,0,6,2] [] [] t165249 = true := by
  dsimp only [t165249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194148_ok,t194149_ok,t194150_ok]
  decide +kernel
def t165248 : CertTree := (.conflictDup 4 7 7 10)
theorem t165248_ok : checkTreeNode 11 72 12 [1,0,9,3,4,10,5,11,6,2] [] [] t165248 = true := by
  decide +kernel
def t165247 : CertTree := (.conflictDup 0 2 2 4)
theorem t165247_ok : checkTreeNode 11 72 12 [1,11,9,3,4,10,5,0,6,2] [] [] t165247 = true := by
  decide +kernel
def t165246 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165246_ok : checkTreeNode 11 72 12 [1,0,9,3,4,10,5,0,6,2] [11] [] t165246 = true := by
  decide +kernel
def t165245 : CertTree := (.advance 2 4 t194147)
theorem t165245_ok : checkTreeNode 11 72 12 [1,10,9,3,4,0,5,0,6,2] [] [] t165245 = true := by
  dsimp only [t165245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194147_ok]
  decide +kernel
def t165244 : CertTree := (.branch false t194144 [(2,t194145),(5,t194146)])
theorem t165244_ok : checkTreeNode 11 72 12 [1,9,0,3,4,0,5,11,6,2] [] [] t165244 = true := by
  dsimp only [t165244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194144_ok,t194145_ok,t194146_ok]
  decide +kernel
def t165243 : CertTree := (.branch false t194141 [(2,t194142),(7,t194143)])
theorem t165243_ok : checkTreeNode 11 72 12 [1,9,0,3,4,11,5,0,6,2] [] [] t165243 = true := by
  dsimp only [t165243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194141_ok,t194142_ok,t194143_ok]
  decide +kernel
def t165242 : CertTree := (.branch false t194138 [(5,t194139),(7,t194140)])
theorem t165242_ok : checkTreeNode 11 72 12 [1,9,11,3,4,0,5,0,6,2] [] [] t165242 = true := by
  dsimp only [t165242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194138_ok,t194139_ok,t194140_ok]
  decide +kernel
def t165241 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t165241_ok : checkTreeNode 11 72 12 [1,9,0,3,4,0,5,0,6,2] [11] [] t165241 = true := by
  decide +kernel
def t165240 : CertTree := (.advance 8 10 t194137)
theorem t165240_ok : checkTreeNode 11 72 12 [1,8,0,3,4,0,5,6,10,2] [] [] t165240 = true := by
  dsimp only [t165240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194137_ok]
  decide +kernel
def t165239 : CertTree := (.branch false t194134 [(2,t194135),(8,t194136)])
theorem t165239_ok : checkTreeNode 11 72 12 [1,8,0,3,4,10,5,6,0,2] [] [] t165239 = true := by
  dsimp only [t165239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194134_ok,t194135_ok,t194136_ok]
  decide +kernel
def t165238 : CertTree := (.conflictDup 5 7 7 9)
theorem t165238_ok : checkTreeNode 11 72 12 [1,0,0,3,4,5,11,10,6,2] [] [] t165238 = true := by
  decide +kernel
def t165237 : CertTree := (.conflictDup 2 5 7 10)
theorem t165237_ok : checkTreeNode 11 72 12 [1,0,11,3,4,5,0,10,6,2] [] [] t165237 = true := by
  decide +kernel
def t165236 : CertTree := (.conflictDup 0 2 3 6)
theorem t165236_ok : checkTreeNode 11 72 12 [1,11,0,3,4,5,0,10,6,2] [] [] t165236 = true := by
  decide +kernel
def t165235 : CertTree := (.dual 50 [(2,p 0x1528e612728939069a2882),(1,p 0x1520e60e72873906962882),(2,p 0x151ce60e72873905962882),(8,p 0x1084)] [])
theorem t165235_ok : checkTreeNode 11 72 12 [1,0,0,3,4,5,0,10,6,2] [11] [] t165235 = true := by
  decide +kernel
def t165234 : CertTree := (.conflictDup 4 7 7 10)
theorem t165234_ok : checkTreeNode 11 72 12 [1,0,0,3,4,5,10,11,6,2] [] [] t165234 = true := by
  decide +kernel
def t165233 : CertTree := (.dual 5003 [(278,p 0xa94838a418520a25041a3082),(1111,p 0x21080a1082)] [])
theorem t165233_ok : checkTreeNode 11 72 12 [1,0,11,3,4,5,10,0,6,2] [] [] t165233 = true := by
  decide +kernel
def t165232 : CertTree := (.conflictDup 0 2 3 6)
theorem t165232_ok : checkTreeNode 11 72 12 [1,11,0,3,4,5,10,0,6,2] [] [] t165232 = true := by
  decide +kernel
def t165231 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t165231_ok : checkTreeNode 11 72 12 [1,0,0,3,4,5,10,0,6,2] [11] [] t165231 = true := by
  decide +kernel
def t165230 : CertTree := (.conflictDup 5 7 7 10)
theorem t165230_ok : checkTreeNode 11 72 12 [1,0,0,3,4,5,11,6,8,2] [] [] t165230 = true := by
  decide +kernel
def t165229 : CertTree := (.conflictDup 2 4 7 9)
theorem t165229_ok : checkTreeNode 11 72 12 [1,0,11,3,4,5,0,6,8,2] [] [] t165229 = true := by
  decide +kernel
def t165228 : CertTree := (.conflictDup 0 2 3 6)
theorem t165228_ok : checkTreeNode 11 72 12 [1,11,0,3,4,5,0,6,8,2] [] [] t165228 = true := by
  decide +kernel
def t165227 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t165227_ok : checkTreeNode 11 72 12 [1,0,0,3,4,5,0,6,8,2] [11] [] t165227 = true := by
  decide +kernel
def t165226 : CertTree := (.branch false t194131 [(2,t194132),(5,t194133)])
theorem t165226_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,11,9,8,2] [] [] t165226 = true := by
  dsimp only [t165226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194131_ok,t194132_ok,t194133_ok]
  decide +kernel
def t165225 : CertTree := (.branch false t194128 [(2,t194129),(6,t194130)])
theorem t165225_ok : checkTreeNode 11 72 12 [1,5,0,3,4,11,0,9,8,2] [] [] t165225 = true := by
  dsimp only [t165225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194128_ok,t194129_ok,t194130_ok]
  decide +kernel
def t165224 : CertTree := (.conflictDup 1 4 7 10)
theorem t165224_ok : checkTreeNode 11 72 12 [1,5,11,3,4,0,0,9,8,2] [] [] t165224 = true := by
  decide +kernel
def t165223 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t165223_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,0,9,8,2] [11] [] t165223 = true := by
  decide +kernel
def t165222 : CertTree := (.branch false t194125 [(2,t194126),(5,t194127)])
theorem t165222_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,9,11,8,2] [] [] t165222 = true := by
  dsimp only [t165222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194125_ok,t194126_ok,t194127_ok]
  decide +kernel
def t165221 : CertTree := (.branch false t194122 [(2,t194123),(7,t194124)])
theorem t165221_ok : checkTreeNode 11 72 12 [1,5,0,3,4,11,9,0,8,2] [] [] t165221 = true := by
  dsimp only [t165221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194122_ok,t194123_ok,t194124_ok]
  decide +kernel
def t165220 : CertTree := (.dual 4 [(1,p 0x2a420e3c63143188)] [])
theorem t165220_ok : checkTreeNode 11 72 12 [1,5,11,3,4,0,9,0,8,2] [] [] t165220 = true := by
  decide +kernel
def t165219 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x421034631418c6)] [])
theorem t165219_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,9,0,8,2] [11] [] t165219 = true := by
  decide +kernel
def t165218 : CertTree := (.branch false t194119 [(2,t194120),(6,t194121)])
theorem t165218_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,0,11,8,2] [] [] t165218 = true := by
  dsimp only [t165218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194119_ok,t194120_ok,t194121_ok]
  decide +kernel
def t165217 : CertTree := (.branch false t194116 [(2,t194117),(7,t194118)])
theorem t165217_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,11,0,8,2] [] [] t165217 = true := by
  dsimp only [t165217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194116_ok,t194117_ok,t194118_ok]
  decide +kernel
def t165216 : CertTree := (.conflictDup 1 3 3 6)
theorem t165216_ok : checkTreeNode 11 72 12 [1,5,11,3,4,9,0,0,8,2] [] [] t165216 = true := by
  decide +kernel
def t165215 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t165215_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,0,0,8,2] [11] [] t165215 = true := by
  decide +kernel
def t165214 : CertTree := (.branch false t194113 [(2,t194114),(5,t194115)])
theorem t165214_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,10,8,9,2] [] [] t165214 = true := by
  dsimp only [t165214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194113_ok,t194114_ok,t194115_ok]
  decide +kernel
def t165213 : CertTree := (.conflictDup 5 7 7 10)
theorem t165213_ok : checkTreeNode 11 72 12 [1,5,0,3,4,11,9,8,10,2] [] [] t165213 = true := by
  decide +kernel
def t165212 : CertTree := (.conflictDup 0 4 7 10)
theorem t165212_ok : checkTreeNode 11 72 12 [1,5,11,3,4,0,9,8,10,2] [] [] t165212 = true := by
  decide +kernel
def t165211 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t165211_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,9,8,10,2] [11] [] t165211 = true := by
  decide +kernel
def t165210 : CertTree := (.conflictDup 5 7 7 10)
theorem t165210_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,11,8,10,2] [] [] t165210 = true := by
  decide +kernel
def t165209 : CertTree := (.conflictDup 0 4 7 10)
theorem t165209_ok : checkTreeNode 11 72 12 [1,5,11,3,4,9,0,8,10,2] [] [] t165209 = true := by
  decide +kernel
def t165208 : CertTree := (.dual 16 [(1,p 0x2a39cc2c518828c2),(1,p 0x2239cc2c418820c2),(8,p 0x39ce)] [])
theorem t165208_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,0,8,10,2] [11] [] t165208 = true := by
  decide +kernel
def t165207 : CertTree := (.conflictDup 4 6 8 10)
theorem t165207_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,10,8,11,2] [] [] t165207 = true := by
  decide +kernel
def t165206 : CertTree := (.conflictDup 2 5 6 8)
theorem t165206_ok : checkTreeNode 11 72 12 [1,5,11,3,4,9,10,8,0,2] [] [] t165206 = true := by
  decide +kernel
def t165205 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t165205_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,10,8,0,2] [11] [] t165205 = true := by
  decide +kernel
def t165204 : CertTree := (.branch false t194110 [(2,t194111),(5,t194112)])
theorem t165204_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,8,10,9,2] [] [] t165204 = true := by
  dsimp only [t165204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194110_ok,t194111_ok,t194112_ok]
  decide +kernel
def t165203 : CertTree := (.branch false t194107 [(2,t194108),(7,t194109)])
theorem t165203_ok : checkTreeNode 11 72 12 [1,5,0,3,4,10,8,0,9,2] [] [] t165203 = true := by
  dsimp only [t165203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194107_ok,t194108_ok,t194109_ok]
  decide +kernel
def t165202 : CertTree := (.conflictDup 5 7 7 9)
theorem t165202_ok : checkTreeNode 11 72 12 [1,5,0,3,4,11,8,9,10,2] [] [] t165202 = true := by
  decide +kernel
def t165201 : CertTree := (.conflictDup 1 4 7 9)
theorem t165201_ok : checkTreeNode 11 72 12 [1,5,11,3,4,0,8,9,10,2] [] [] t165201 = true := by
  decide +kernel
def t165200 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t165200_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,8,9,10,2] [11] [] t165200 = true := by
  decide +kernel
def t165199 : CertTree := (.conflictDup 4 7 7 9)
theorem t165199_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,8,11,10,2] [] [] t165199 = true := by
  decide +kernel
def t165198 : CertTree := (.conflictDup 0 3 5 7)
theorem t165198_ok : checkTreeNode 11 72 12 [1,5,11,3,4,9,8,0,10,2] [] [] t165198 = true := by
  decide +kernel
def t165197 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t165197_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,8,0,10,2] [11] [] t165197 = true := by
  decide +kernel
def t165196 : CertTree := (.conflictDup 4 6 8 10)
theorem t165196_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,8,10,11,2] [] [] t165196 = true := by
  decide +kernel
def t165195 : CertTree := (.conflictDup 2 5 6 8)
theorem t165195_ok : checkTreeNode 11 72 12 [1,5,11,3,4,9,8,10,0,2] [] [] t165195 = true := by
  decide +kernel
def t165194 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165194_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,8,10,0,2] [11] [] t165194 = true := by
  decide +kernel
def t165193 : CertTree := (.advance 4 6 t194106)
theorem t165193_ok : checkTreeNode 11 72 12 [1,5,0,3,4,8,0,10,9,2] [] [] t165193 = true := by
  dsimp only [t165193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194106_ok]
  decide +kernel
def t165192 : CertTree := (.advance 4 6 t194105)
theorem t165192_ok : checkTreeNode 11 72 12 [1,5,0,3,4,8,10,0,9,2] [] [] t165192 = true := by
  dsimp only [t165192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194105_ok]
  decide +kernel
def t165191 : CertTree := (.conflictDup 4 7 7 10)
theorem t165191_ok : checkTreeNode 11 72 12 [1,5,0,3,4,8,10,9,11,2] [] [] t165191 = true := by
  decide +kernel
def t165190 : CertTree := (.conflictDup 1 4 6 8)
theorem t165190_ok : checkTreeNode 11 72 12 [1,5,11,3,4,8,10,9,0,2] [] [] t165190 = true := by
  decide +kernel
def t165189 : CertTree := (.dual 20 [(1,p 0x15292814938a498524a3c718838c2),(5,p 0xa4a418c6)] [])
theorem t165189_ok : checkTreeNode 11 72 12 [1,5,0,3,4,8,10,9,0,2] [11] [] t165189 = true := by
  decide +kernel
def t165188 : CertTree := (.conflictDup 4 7 7 9)
theorem t165188_ok : checkTreeNode 11 72 12 [1,5,0,3,4,8,9,10,11,2] [] [] t165188 = true := by
  decide +kernel
def t165187 : CertTree := (.conflictDup 1 4 6 8)
theorem t165187_ok : checkTreeNode 11 72 12 [1,5,11,3,4,8,9,10,0,2] [] [] t165187 = true := by
  decide +kernel
def t165186 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165186_ok : checkTreeNode 11 72 12 [1,5,0,3,4,8,9,10,0,2] [11] [] t165186 = true := by
  decide +kernel
def t128669 : CertTree := (.conflictDup 3 6 7 10)
theorem t128669_ok : checkTreeNode 11 72 11 [1,0,0,3,4,10,5,9,6,2] [] [] t128669 = true := by
  decide +kernel
def t128668 : CertTree := (.conflictDup 2 5 7 10)
theorem t128668_ok : checkTreeNode 11 72 11 [1,0,10,3,4,0,5,9,6,2] [] [] t128668 = true := by
  decide +kernel
def t128667 : CertTree := (.advance 0 2 t165250)
theorem t128667_ok : checkTreeNode 11 72 11 [1,10,0,3,4,0,5,9,6,2] [] [] t128667 = true := by
  dsimp only [t128667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165250_ok]
  decide +kernel
def t128666 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t128666_ok : checkTreeNode 11 72 11 [1,0,0,3,4,0,5,9,6,2] [10] [] t128666 = true := by
  decide +kernel
def t128665 : CertTree := (.conflictDup 4 7 7 10)
theorem t128665_ok : checkTreeNode 11 72 11 [1,0,0,3,4,9,5,10,6,2] [] [] t128665 = true := by
  decide +kernel
def t128664 : CertTree := (.conflictDup 2 4 4 6)
theorem t128664_ok : checkTreeNode 11 72 11 [1,0,10,3,4,9,5,0,6,2] [] [] t128664 = true := by
  decide +kernel
def t128663 : CertTree := (.advance 0 2 t165249)
theorem t128663_ok : checkTreeNode 11 72 11 [1,10,0,3,4,9,5,0,6,2] [] [] t128663 = true := by
  dsimp only [t128663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165249_ok]
  decide +kernel
def t128662 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t128662_ok : checkTreeNode 11 72 11 [1,0,0,3,4,9,5,0,6,2] [10] [] t128662 = true := by
  decide +kernel
def t128661 : CertTree := (.conflictDup 2 5 7 9)
theorem t128661_ok : checkTreeNode 11 72 11 [1,0,9,3,4,0,5,10,6,2] [] [] t128661 = true := by
  decide +kernel
def t128660 : CertTree := (.branch false t165246 [(1,t165247),(7,t165248)])
theorem t128660_ok : checkTreeNode 11 72 11 [1,0,9,3,4,10,5,0,6,2] [] [] t128660 = true := by
  dsimp only [t128660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165246_ok,t165247_ok,t165248_ok]
  decide +kernel
def t128659 : CertTree := (.advance 0 2 t165245)
theorem t128659_ok : checkTreeNode 11 72 11 [1,10,9,3,4,0,5,0,6,2] [] [] t128659 = true := by
  dsimp only [t128659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165245_ok]
  decide +kernel
def t128658 : CertTree := (.dual 9999 [(667,p 0x15290726398a1cc4162082),(666,p 0x15290722398a1cc4122082),(1334,p 0x1084)] [])
theorem t128658_ok : checkTreeNode 11 72 11 [1,0,9,3,4,0,5,0,6,2] [10] [] t128658 = true := by
  decide +kernel
def t128657 : CertTree := (.branch false t165241 [(2,t165242),(5,t165243),(7,t165244)])
theorem t128657_ok : checkTreeNode 11 72 11 [1,9,0,3,4,0,5,0,6,2] [] [] t128657 = true := by
  dsimp only [t128657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165241_ok,t165242_ok,t165243_ok,t165244_ok]
  decide +kernel
def t128656 : CertTree := (.advance 6 8 t165240)
theorem t128656_ok : checkTreeNode 11 72 11 [1,8,0,3,4,0,5,6,10,2] [] [] t128656 = true := by
  dsimp only [t128656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165240_ok]
  decide +kernel
def t128655 : CertTree := (.advance 6 8 t165239)
theorem t128655_ok : checkTreeNode 11 72 11 [1,8,0,3,4,10,5,6,0,2] [] [] t128655 = true := by
  dsimp only [t128655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165239_ok]
  decide +kernel
def t128654 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t128654_ok : checkTreeNode 11 72 11 [1,8,10,3,4,0,5,6,0,2] [] [] t128654 = true := by
  decide +kernel
def t128653 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t128653_ok : checkTreeNode 11 72 11 [1,8,0,3,4,0,5,6,0,2] [10] [] t128653 = true := by
  decide +kernel
def t128652 : CertTree := (.branch false t165235 [(1,t165236),(2,t165237),(6,t165238)])
theorem t128652_ok : checkTreeNode 11 72 11 [1,0,0,3,4,5,0,10,6,2] [] [] t128652 = true := by
  dsimp only [t128652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165235_ok,t165236_ok,t165237_ok,t165238_ok]
  decide +kernel
def t128651 : CertTree := (.branch false t165231 [(1,t165232),(2,t165233),(7,t165234)])
theorem t128651_ok : checkTreeNode 11 72 11 [1,0,0,3,4,5,10,0,6,2] [] [] t128651 = true := by
  dsimp only [t128651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165231_ok,t165232_ok,t165233_ok,t165234_ok]
  decide +kernel
def t128650 : CertTree := (.dual 2 [(1,p 0x4cf1ce60a1082)] [])
theorem t128650_ok : checkTreeNode 11 72 11 [1,0,10,3,4,5,0,0,6,2] [] [] t128650 = true := by
  decide +kernel
def t128649 : CertTree := (.dual 2 [(1,p 0x44739c20c6),(1,p 0x2239ce)] [])
theorem t128649_ok : checkTreeNode 11 72 11 [1,10,0,3,4,5,0,0,6,2] [] [] t128649 = true := by
  decide +kernel
def t128648 : CertTree := (.dual 50 [(2,p 0x55528e612728939069a2882),(1,p 0x55520e60e72873906962882),(2,p 0x5551ce60e72873905962882),(5,p 0x84201084),(3,p 0x1084)] [])
theorem t128648_ok : checkTreeNode 11 72 11 [1,0,0,3,4,5,0,0,6,2] [10] [] t128648 = true := by
  decide +kernel
def t128647 : CertTree := (.branch false t165227 [(1,t165228),(2,t165229),(6,t165230)])
theorem t128647_ok : checkTreeNode 11 72 11 [1,0,0,3,4,5,0,6,8,2] [] [] t128647 = true := by
  dsimp only [t128647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165227_ok,t165228_ok,t165229_ok,t165230_ok]
  decide +kernel
def t128646 : CertTree := (.branch false t165223 [(2,t165224),(5,t165225),(6,t165226)])
theorem t128646_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,0,9,8,2] [] [] t128646 = true := by
  dsimp only [t128646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165223_ok,t165224_ok,t165225_ok,t165226_ok]
  decide +kernel
def t128645 : CertTree := (.branch false t165219 [(2,t165220),(5,t165221),(7,t165222)])
theorem t128645_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,9,0,8,2] [] [] t128645 = true := by
  dsimp only [t128645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165219_ok,t165220_ok,t165221_ok,t165222_ok]
  decide +kernel
def t128644 : CertTree := (.branch false t165215 [(2,t165216),(6,t165217),(7,t165218)])
theorem t128644_ok : checkTreeNode 11 72 11 [1,5,0,3,4,9,0,0,8,2] [] [] t128644 = true := by
  dsimp only [t128644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165215_ok,t165216_ok,t165217_ok,t165218_ok]
  decide +kernel
def t128643 : CertTree := (.advance 8 10 t165214)
theorem t128643_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,10,8,9,2] [] [] t128643 = true := by
  dsimp only [t128643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165214_ok]
  decide +kernel
def t128642 : CertTree := (.conflictDup 3 6 7 9)
theorem t128642_ok : checkTreeNode 11 72 11 [1,5,0,3,4,10,0,8,9,2] [] [] t128642 = true := by
  decide +kernel
def t128641 : CertTree := (.conflictDup 0 4 7 10)
theorem t128641_ok : checkTreeNode 11 72 11 [1,5,10,3,4,0,0,8,9,2] [] [] t128641 = true := by
  decide +kernel
def t128640 : CertTree := (.dual 16 [(1,p 0x153c731431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t128640_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,0,8,9,2] [10] [] t128640 = true := by
  decide +kernel
def t128639 : CertTree := (.branch false t165211 [(2,t165212),(5,t165213)])
theorem t128639_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,9,8,10,2] [] [] t128639 = true := by
  dsimp only [t128639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165211_ok,t165212_ok,t165213_ok]
  decide +kernel
def t128638 : CertTree := (.conflictDup 3 6 6 8)
theorem t128638_ok : checkTreeNode 11 72 11 [1,5,0,3,4,10,9,8,0,2] [] [] t128638 = true := by
  decide +kernel
def t128637 : CertTree := (.conflictDup 2 5 6 8)
theorem t128637_ok : checkTreeNode 11 72 11 [1,5,10,3,4,0,9,8,0,2] [] [] t128637 = true := by
  decide +kernel
def t128636 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e4c731439882c518820c2),(666,p 0x54a4a0524e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t128636_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,9,8,0,2] [10] [] t128636 = true := by
  decide +kernel
def t128635 : CertTree := (.branch false t165208 [(2,t165209),(6,t165210)])
theorem t128635_ok : checkTreeNode 11 72 11 [1,5,0,3,4,9,0,8,10,2] [] [] t128635 = true := by
  dsimp only [t128635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165208_ok,t165209_ok,t165210_ok]
  decide +kernel
def t128634 : CertTree := (.branch false t165205 [(2,t165206),(8,t165207)])
theorem t128634_ok : checkTreeNode 11 72 11 [1,5,0,3,4,9,10,8,0,2] [] [] t128634 = true := by
  dsimp only [t128634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165205_ok,t165206_ok,t165207_ok]
  decide +kernel
def t128633 : CertTree := (.conflictDup 2 4 4 6)
theorem t128633_ok : checkTreeNode 11 72 11 [1,5,10,3,4,9,0,8,0,2] [] [] t128633 = true := by
  decide +kernel
def t128632 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t128632_ok : checkTreeNode 11 72 11 [1,5,0,3,4,9,0,8,0,2] [10] [] t128632 = true := by
  decide +kernel
def t128631 : CertTree := (.advance 8 10 t165204)
theorem t128631_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,8,10,9,2] [] [] t128631 = true := by
  dsimp only [t128631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165204_ok]
  decide +kernel
def t128630 : CertTree := (.advance 8 10 t165203)
theorem t128630_ok : checkTreeNode 11 72 11 [1,5,0,3,4,10,8,0,9,2] [] [] t128630 = true := by
  dsimp only [t128630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165203_ok]
  decide +kernel
def t128629 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t128629_ok : checkTreeNode 11 72 11 [1,5,10,3,4,0,8,0,9,2] [] [] t128629 = true := by
  decide +kernel
def t128628 : CertTree := (.dual 10002 [(370,p 0x2a520e4c8314418834618830c2),(618,p 0x2a520e44731439882c518828c2),(61,p 0x4a103463143188),(247,p 0x9420318c),(432,p 0x8420318c),(926,p 0x4210)] [])
theorem t128628_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,8,0,9,2] [10] [] t128628 = true := by
  decide +kernel
def t128627 : CertTree := (.branch false t165200 [(2,t165201),(5,t165202)])
theorem t128627_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,8,9,10,2] [] [] t128627 = true := by
  dsimp only [t128627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165200_ok,t165201_ok,t165202_ok]
  decide +kernel
def t128626 : CertTree := (.conflictDup 3 6 6 8)
theorem t128626_ok : checkTreeNode 11 72 11 [1,5,0,3,4,10,8,9,0,2] [] [] t128626 = true := by
  decide +kernel
def t128625 : CertTree := (.conflictDup 2 5 6 8)
theorem t128625_ok : checkTreeNode 11 72 11 [1,5,10,3,4,0,8,9,0,2] [] [] t128625 = true := by
  decide +kernel
def t128624 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e4c731439882c518820c2),(666,p 0x54a4a0524e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t128624_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,8,9,0,2] [10] [] t128624 = true := by
  decide +kernel
def t128623 : CertTree := (.branch false t165197 [(2,t165198),(7,t165199)])
theorem t128623_ok : checkTreeNode 11 72 11 [1,5,0,3,4,9,8,0,10,2] [] [] t128623 = true := by
  dsimp only [t128623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165197_ok,t165198_ok,t165199_ok]
  decide +kernel
def t128622 : CertTree := (.branch false t165194 [(2,t165195),(8,t165196)])
theorem t128622_ok : checkTreeNode 11 72 11 [1,5,0,3,4,9,8,10,0,2] [] [] t128622 = true := by
  dsimp only [t128622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165194_ok,t165195_ok,t165196_ok]
  decide +kernel
def t128621 : CertTree := (.conflictDup 2 5 5 7)
theorem t128621_ok : checkTreeNode 11 72 11 [1,5,10,3,4,9,8,0,0,2] [] [] t128621 = true := by
  decide +kernel
def t128620 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t128620_ok : checkTreeNode 11 72 11 [1,5,0,3,4,9,8,0,0,2] [10] [] t128620 = true := by
  decide +kernel
def t128619 : CertTree := (.advance 8 10 t165193)
theorem t128619_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,0,10,9,2] [] [] t128619 = true := by
  dsimp only [t128619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165193_ok]
  decide +kernel
def t128618 : CertTree := (.advance 8 10 t165192)
theorem t128618_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,10,0,9,2] [] [] t128618 = true := by
  dsimp only [t128618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165192_ok]
  decide +kernel
def t128617 : CertTree := (.conflictDup 1 3 3 6)
theorem t128617_ok : checkTreeNode 11 72 11 [1,5,10,3,4,8,0,0,9,2] [] [] t128617 = true := by
  decide +kernel
def t128616 : CertTree := (.dual 1 [(1,p 0x44739c2106)] [])
theorem t128616_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,0,0,9,2] [10] [] t128616 = true := by
  decide +kernel
def t128615 : CertTree := (.conflictDup 4 6 8 10)
theorem t128615_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,0,9,10,2] [] [] t128615 = true := by
  decide +kernel
def t128614 : CertTree := (.branch false t165189 [(2,t165190),(8,t165191)])
theorem t128614_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,10,9,0,2] [] [] t128614 = true := by
  dsimp only [t128614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165189_ok,t165190_ok,t165191_ok]
  decide +kernel
def t128613 : CertTree := (.conflictDup 1 3 3 6)
theorem t128613_ok : checkTreeNode 11 72 11 [1,5,10,3,4,8,0,9,0,2] [] [] t128613 = true := by
  decide +kernel
def t128612 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t128612_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,0,9,0,2] [10] [] t128612 = true := by
  decide +kernel
def t128611 : CertTree := (.conflictDup 4 6 8 10)
theorem t128611_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,9,0,10,2] [] [] t128611 = true := by
  decide +kernel
def t128610 : CertTree := (.branch false t165186 [(2,t165187),(8,t165188)])
theorem t128610_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,9,10,0,2] [] [] t128610 = true := by
  dsimp only [t128610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165186_ok,t165187_ok,t165188_ok]
  decide +kernel
def t128609 : CertTree := (.conflictDup 2 5 5 7)
theorem t128609_ok : checkTreeNode 11 72 11 [1,5,10,3,4,8,9,0,0,2] [] [] t128609 = true := by
  decide +kernel
def t128608 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t128608_ok : checkTreeNode 11 72 11 [1,5,0,3,4,8,9,0,0,2] [10] [] t128608 = true := by
  decide +kernel
def t89172 : CertTree := (.branch false t128666 [(1,t128667),(2,t128668),(5,t128669)])
theorem t89172_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,5,9,6,2] [] [] t89172 = true := by
  dsimp only [t89172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128666_ok,t128667_ok,t128668_ok,t128669_ok]
  decide +kernel
def t89171 : CertTree := (.branch false t128662 [(1,t128663),(2,t128664),(7,t128665)])
theorem t89171_ok : checkTreeNode 11 72 10 [1,0,0,3,4,9,5,0,6,2] [] [] t89171 = true := by
  dsimp only [t89171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128662_ok,t128663_ok,t128664_ok,t128665_ok]
  decide +kernel
def t89170 : CertTree := (.branch false t128658 [(1,t128659),(5,t128660),(7,t128661)])
theorem t89170_ok : checkTreeNode 11 72 10 [1,0,9,3,4,0,5,0,6,2] [] [] t89170 = true := by
  dsimp only [t89170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128658_ok,t128659_ok,t128660_ok,t128661_ok]
  decide +kernel
def t89169 : CertTree := (.advance 0 2 t128657)
theorem t89169_ok : checkTreeNode 11 72 10 [1,9,0,3,4,0,5,0,6,2] [] [] t89169 = true := by
  dsimp only [t89169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128657_ok]
  decide +kernel
def t89168 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t89168_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,5,0,6,2] [9] [] t89168 = true := by
  decide +kernel
def t89167 : CertTree := (.conflictDup 3 6 7 10)
theorem t89167_ok : checkTreeNode 11 72 10 [1,0,0,3,4,9,5,6,8,2] [] [] t89167 = true := by
  decide +kernel
def t89166 : CertTree := (.conflictDup 2 5 7 10)
theorem t89166_ok : checkTreeNode 11 72 10 [1,0,9,3,4,0,5,6,8,2] [] [] t89166 = true := by
  decide +kernel
def t89165 : CertTree := (.conflictDup 0 2 8 10)
theorem t89165_ok : checkTreeNode 11 72 10 [1,9,0,3,4,0,5,6,8,2] [] [] t89165 = true := by
  decide +kernel
def t89164 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t89164_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,5,6,8,2] [9] [] t89164 = true := by
  decide +kernel
def t89163 : CertTree := (.branch false t128653 [(2,t128654),(5,t128655),(8,t128656)])
theorem t89163_ok : checkTreeNode 11 72 10 [1,8,0,3,4,0,5,6,0,2] [] [] t89163 = true := by
  dsimp only [t89163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128653_ok,t128654_ok,t128655_ok,t128656_ok]
  decide +kernel
def t89162 : CertTree := (.branch false t128648 [(1,t128649),(2,t128650),(6,t128651),(7,t128652)])
theorem t89162_ok : checkTreeNode 11 72 10 [1,0,0,3,4,5,0,0,6,2] [] [] t89162 = true := by
  dsimp only [t89162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128648_ok,t128649_ok,t128650_ok,t128651_ok,t128652_ok]
  decide +kernel
def t89161 : CertTree := (.advance 8 10 t128647)
theorem t89161_ok : checkTreeNode 11 72 10 [1,0,0,3,4,5,0,6,8,2] [] [] t89161 = true := by
  dsimp only [t89161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128647_ok]
  decide +kernel
def t89160 : CertTree := (.advance 8 10 t128646)
theorem t89160_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,0,9,8,2] [] [] t89160 = true := by
  dsimp only [t89160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128646_ok]
  decide +kernel
def t89159 : CertTree := (.advance 8 10 t128645)
theorem t89159_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,9,0,8,2] [] [] t89159 = true := by
  dsimp only [t89159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128645_ok]
  decide +kernel
def t89158 : CertTree := (.advance 8 10 t128644)
theorem t89158_ok : checkTreeNode 11 72 10 [1,5,0,3,4,9,0,0,8,2] [] [] t89158 = true := by
  dsimp only [t89158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128644_ok]
  decide +kernel
def t89157 : CertTree := (.dual 2 [(2,p 0x89e318c)] [])
theorem t89157_ok : checkTreeNode 11 72 10 [1,5,9,3,4,0,0,0,8,2] [] [] t89157 = true := by
  decide +kernel
def t89156 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t89156_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,0,0,8,2] [9] [] t89156 = true := by
  decide +kernel
def t89155 : CertTree := (.branch false t128640 [(2,t128641),(5,t128642),(6,t128643)])
theorem t89155_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,0,8,9,2] [] [] t89155 = true := by
  dsimp only [t89155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128640_ok,t128641_ok,t128642_ok,t128643_ok]
  decide +kernel
def t89154 : CertTree := (.branch false t128636 [(2,t128637),(5,t128638),(8,t128639)])
theorem t89154_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,9,8,0,2] [] [] t89154 = true := by
  dsimp only [t89154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128636_ok,t128637_ok,t128638_ok,t128639_ok]
  decide +kernel
def t89153 : CertTree := (.branch false t128632 [(2,t128633),(6,t128634),(8,t128635)])
theorem t89153_ok : checkTreeNode 11 72 10 [1,5,0,3,4,9,0,8,0,2] [] [] t89153 = true := by
  dsimp only [t89153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128632_ok,t128633_ok,t128634_ok,t128635_ok]
  decide +kernel
def t89152 : CertTree := (.dual 8 [(1,p 0xa9494154473143188),(1,p 0xa4a479a318a)] [])
theorem t89152_ok : checkTreeNode 11 72 10 [1,5,9,3,4,0,0,8,0,2] [] [] t89152 = true := by
  decide +kernel
def t89151 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t89151_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,0,8,0,2] [9] [] t89151 = true := by
  decide +kernel
def t89150 : CertTree := (.branch false t128628 [(2,t128629),(5,t128630),(7,t128631)])
theorem t89150_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,8,0,9,2] [] [] t89150 = true := by
  dsimp only [t89150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128628_ok,t128629_ok,t128630_ok,t128631_ok]
  decide +kernel
def t89149 : CertTree := (.branch false t128624 [(2,t128625),(5,t128626),(8,t128627)])
theorem t89149_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,8,9,0,2] [] [] t89149 = true := by
  dsimp only [t89149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128624_ok,t128625_ok,t128626_ok,t128627_ok]
  decide +kernel
def t89148 : CertTree := (.branch false t128620 [(2,t128621),(7,t128622),(8,t128623)])
theorem t89148_ok : checkTreeNode 11 72 10 [1,5,0,3,4,9,8,0,0,2] [] [] t89148 = true := by
  dsimp only [t89148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128620_ok,t128621_ok,t128622_ok,t128623_ok]
  decide +kernel
def t89147 : CertTree := (.dual 8 [(1,p 0xaaa520e4473143188),(1,p 0x1521081a318a)] [])
theorem t89147_ok : checkTreeNode 11 72 10 [1,5,9,3,4,0,8,0,0,2] [] [] t89147 = true := by
  decide +kernel
def t89146 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t89146_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,8,0,0,2] [9] [] t89146 = true := by
  decide +kernel
def t89145 : CertTree := (.branch false t128616 [(2,t128617),(6,t128618),(7,t128619)])
theorem t89145_ok : checkTreeNode 11 72 10 [1,5,0,3,4,8,0,0,9,2] [] [] t89145 = true := by
  dsimp only [t89145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128616_ok,t128617_ok,t128618_ok,t128619_ok]
  decide +kernel
def t89144 : CertTree := (.branch false t128612 [(2,t128613),(6,t128614),(8,t128615)])
theorem t89144_ok : checkTreeNode 11 72 10 [1,5,0,3,4,8,0,9,0,2] [] [] t89144 = true := by
  dsimp only [t89144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128612_ok,t128613_ok,t128614_ok,t128615_ok]
  decide +kernel
def t89143 : CertTree := (.branch false t128608 [(2,t128609),(7,t128610),(8,t128611)])
theorem t89143_ok : checkTreeNode 11 72 10 [1,5,0,3,4,8,9,0,0,2] [] [] t89143 = true := by
  dsimp only [t89143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128608_ok,t128609_ok,t128610_ok,t128611_ok]
  decide +kernel
def t89142 : CertTree := (.conflictDup 2 4 4 6)
theorem t89142_ok : checkTreeNode 11 72 10 [1,5,9,3,4,8,0,0,0,2] [] [] t89142 = true := by
  decide +kernel
def t89141 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t89141_ok : checkTreeNode 11 72 10 [1,5,0,3,4,8,0,0,0,2] [9] [] t89141 = true := by
  decide +kernel
def t53569 : CertTree := (.branch false t89168 [(1,t89169),(2,t89170),(5,t89171),(7,t89172)])
theorem t53569_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,5,0,6,2] [] [] t53569 = true := by
  dsimp only [t53569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89168_ok,t89169_ok,t89170_ok,t89171_ok,t89172_ok]
  decide +kernel
def t53568 : CertTree := (.branch false t89164 [(1,t89165),(2,t89166),(5,t89167)])
theorem t53568_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,5,6,8,2] [] [] t53568 = true := by
  dsimp only [t53568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89164_ok,t89165_ok,t89166_ok,t89167_ok]
  decide +kernel
def t53567 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t53567_ok : checkTreeNode 11 72 9 [1,0,0,3,4,8,5,6,0,2] [] [] t53567 = true := by
  decide +kernel
def t53566 : CertTree := (.conflictDup 2 4 6 8)
theorem t53566_ok : checkTreeNode 11 72 9 [1,0,8,3,4,0,5,6,0,2] [] [] t53566 = true := by
  decide +kernel
def t53565 : CertTree := (.advance 0 2 t89163)
theorem t53565_ok : checkTreeNode 11 72 9 [1,8,0,3,4,0,5,6,0,2] [] [] t53565 = true := by
  dsimp only [t53565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89163_ok]
  decide +kernel
def t53564 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t53564_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,5,6,0,2] [8] [] t53564 = true := by
  decide +kernel
def t53563 : CertTree := (.advance 4 6 t89162)
theorem t53563_ok : checkTreeNode 11 72 9 [1,0,0,3,4,5,0,0,6,2] [] [] t53563 = true := by
  dsimp only [t53563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89162_ok]
  decide +kernel
def t53562 : CertTree := (.advance 4 6 t89161)
theorem t53562_ok : checkTreeNode 11 72 9 [1,0,0,3,4,5,0,6,8,2] [] [] t53562 = true := by
  dsimp only [t53562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89161_ok]
  decide +kernel
def t53561 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t53561_ok : checkTreeNode 11 72 9 [1,0,0,3,4,5,8,6,0,2] [] [] t53561 = true := by
  decide +kernel
def t53560 : CertTree := (.dual 10002 [(1667,p 0x2a525044839839ca1ce4122082),(1666,p 0x5252)] [])
theorem t53560_ok : checkTreeNode 11 72 9 [1,0,8,3,4,5,0,6,0,2] [] [] t53560 = true := by
  decide +kernel
def t53559 : CertTree := (.conflictDup 0 2 4 6)
theorem t53559_ok : checkTreeNode 11 72 9 [1,8,0,3,4,5,0,6,0,2] [] [] t53559 = true := by
  decide +kernel
def t53558 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t53558_ok : checkTreeNode 11 72 9 [1,0,0,3,4,5,0,6,0,2] [8] [] t53558 = true := by
  decide +kernel
def t53557 : CertTree := (.branch false t89156 [(2,t89157),(5,t89158),(6,t89159),(7,t89160)])
theorem t53557_ok : checkTreeNode 11 72 9 [1,5,0,3,4,0,0,0,8,2] [] [] t53557 = true := by
  dsimp only [t53557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89156_ok,t89157_ok,t89158_ok,t89159_ok,t89160_ok]
  decide +kernel
def t53556 : CertTree := (.branch false t89151 [(2,t89152),(5,t89153),(6,t89154),(8,t89155)])
theorem t53556_ok : checkTreeNode 11 72 9 [1,5,0,3,4,0,0,8,0,2] [] [] t53556 = true := by
  dsimp only [t53556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89151_ok,t89152_ok,t89153_ok,t89154_ok,t89155_ok]
  decide +kernel
def t53555 : CertTree := (.branch false t89146 [(2,t89147),(5,t89148),(7,t89149),(8,t89150)])
theorem t53555_ok : checkTreeNode 11 72 9 [1,5,0,3,4,0,8,0,0,2] [] [] t53555 = true := by
  dsimp only [t53555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89146_ok,t89147_ok,t89148_ok,t89149_ok,t89150_ok]
  decide +kernel
def t53554 : CertTree := (.branch false t89141 [(2,t89142),(6,t89143),(7,t89144),(8,t89145)])
theorem t53554_ok : checkTreeNode 11 72 9 [1,5,0,3,4,8,0,0,0,2] [] [] t53554 = true := by
  dsimp only [t53554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89141_ok,t89142_ok,t89143_ok,t89144_ok,t89145_ok]
  decide +kernel
def t53553 : CertTree := (.dual 10001 [(667,p 0x155554483143188),(666,p 0xaaa99e398a),(1334,p 0xaa279a318a)] [])
theorem t53553_ok : checkTreeNode 11 72 9 [1,5,8,3,4,0,0,0,0,2] [] [] t53553 = true := by
  decide +kernel
def t53552 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t53552_ok : checkTreeNode 11 72 9 [1,5,0,3,4,0,0,0,0,2] [8] [] t53552 = true := by
  decide +kernel
def t27445 : CertTree := (.advance 8 10 t53569)
theorem t27445_ok : checkTreeNode 11 72 8 [1,0,0,3,4,0,5,0,6,2] [] [] t27445 = true := by
  dsimp only [t27445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53569_ok]
  decide +kernel
def t27444 : CertTree := (.branch false t53564 [(1,t53565),(2,t53566),(5,t53567),(8,t53568)])
theorem t27444_ok : checkTreeNode 11 72 8 [1,0,0,3,4,0,5,6,0,2] [] [] t27444 = true := by
  dsimp only [t27444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53564_ok,t53565_ok,t53566_ok,t53567_ok,t53568_ok]
  decide +kernel
def t27443 : CertTree := (.advance 8 10 t53563)
theorem t27443_ok : checkTreeNode 11 72 8 [1,0,0,3,4,5,0,0,6,2] [] [] t27443 = true := by
  dsimp only [t27443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53563_ok]
  decide +kernel
def t27442 : CertTree := (.branch false t53558 [(1,t53559),(2,t53560),(6,t53561),(8,t53562)])
theorem t27442_ok : checkTreeNode 11 72 8 [1,0,0,3,4,5,0,6,0,2] [] [] t27442 = true := by
  dsimp only [t27442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53558_ok,t53559_ok,t53560_ok,t53561_ok,t53562_ok]
  decide +kernel
def t27441 : CertTree := (.branch false t53552 [(2,t53553),(5,t53554),(6,t53555),(7,t53556),(8,t53557)])
theorem t27441_ok : checkTreeNode 11 72 8 [1,5,0,3,4,0,0,0,0,2] [] [] t27441 = true := by
  dsimp only [t27441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53552_ok,t53553_ok,t53554_ok,t53555_ok,t53556_ok,t53557_ok]
  decide +kernel
def t11317 : CertTree := (.advance 3 5 t27445)
theorem t11317_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,5,0,6,2] [] [] t11317 = true := by
  dsimp only [t11317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27445_ok]
  decide +kernel
def t11316 : CertTree := (.advance 3 5 t27444)
theorem t11316_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,5,6,0,2] [] [] t11316 = true := by
  dsimp only [t11316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27444_ok]
  decide +kernel
def t11315 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11315_ok : checkTreeNode 11 72 7 [1,0,0,3,4,6,5,0,0,2] [] [] t11315 = true := by
  decide +kernel
def t11314 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t11314_ok : checkTreeNode 11 72 7 [1,0,6,3,4,0,5,0,0,2] [] [] t11314 = true := by
  decide +kernel
def t11313 : CertTree := (.conflictDup 0 2 3 5)
theorem t11313_ok : checkTreeNode 11 72 7 [1,6,0,3,4,0,5,0,0,2] [] [] t11313 = true := by
  decide +kernel
def t11312 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t11312_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,5,0,0,2] [6] [] t11312 = true := by
  decide +kernel
def t11311 : CertTree := (.advance 3 5 t27443)
theorem t11311_ok : checkTreeNode 11 72 7 [1,0,0,3,4,5,0,0,6,2] [] [] t11311 = true := by
  dsimp only [t11311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27443_ok]
  decide +kernel
def t11310 : CertTree := (.advance 3 5 t27442)
theorem t11310_ok : checkTreeNode 11 72 7 [1,0,0,3,4,5,0,6,0,2] [] [] t11310 = true := by
  dsimp only [t11310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27442_ok]
  decide +kernel
def t11309 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11309_ok : checkTreeNode 11 72 7 [1,0,0,3,4,5,6,0,0,2] [] [] t11309 = true := by
  decide +kernel
def t11308 : CertTree := (.conflictDup 2 4 4 6)
theorem t11308_ok : checkTreeNode 11 72 7 [1,0,6,3,4,5,0,0,0,2] [] [] t11308 = true := by
  decide +kernel
def t11307 : CertTree := (.conflictDup 0 2 3 5)
theorem t11307_ok : checkTreeNode 11 72 7 [1,6,0,3,4,5,0,0,0,2] [] [] t11307 = true := by
  decide +kernel
def t11306 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t11306_ok : checkTreeNode 11 72 7 [1,0,0,3,4,5,0,0,0,2] [6] [] t11306 = true := by
  decide +kernel
def t11305 : CertTree := (.conflictDup 2 4 8 10)
theorem t11305_ok : checkTreeNode 11 72 7 [1,0,5,3,4,0,0,0,6,2] [] [] t11305 = true := by
  decide +kernel
def t11304 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t11304_ok : checkTreeNode 11 72 7 [1,0,5,3,4,0,0,6,0,2] [] [] t11304 = true := by
  decide +kernel
def t11303 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t11303_ok : checkTreeNode 11 72 7 [1,0,5,3,4,0,6,0,0,2] [] [] t11303 = true := by
  decide +kernel
def t11302 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11302_ok : checkTreeNode 11 72 7 [1,0,5,3,4,6,0,0,0,2] [] [] t11302 = true := by
  decide +kernel
def t11301 : CertTree := (.conflictDup 0 2 3 5)
theorem t11301_ok : checkTreeNode 11 72 7 [1,6,5,3,4,0,0,0,0,2] [] [] t11301 = true := by
  decide +kernel
def t11300 : CertTree := (.dual 30 [(1,p 0x15555548314398818c3162882),(2,p 0xaaaaa2398a18c4122082),(2,p 0x5553cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t11300_ok : checkTreeNode 11 72 7 [1,0,5,3,4,0,0,0,0,2] [6] [] t11300 = true := by
  decide +kernel
def t11299 : CertTree := (.advance 3 5 t27441)
theorem t11299_ok : checkTreeNode 11 72 7 [1,5,0,3,4,0,0,0,0,2] [] [] t11299 = true := by
  dsimp only [t11299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27441_ok]
  decide +kernel
def t3593 : CertTree := (.branch false t11312 [(1,t11313),(2,t11314),(5,t11315),(7,t11316),(8,t11317)])
theorem t3593_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,5,0,0,2] [] [] t3593 = true := by
  dsimp only [t3593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11312_ok,t11313_ok,t11314_ok,t11315_ok,t11316_ok,t11317_ok]
  decide +kernel
def t3592 : CertTree := (.branch false t11306 [(1,t11307),(2,t11308),(6,t11309),(7,t11310),(8,t11311)])
theorem t3592_ok : checkTreeNode 11 72 6 [1,0,0,3,4,5,0,0,0,2] [] [] t3592 = true := by
  dsimp only [t3592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11306_ok,t11307_ok,t11308_ok,t11309_ok,t11310_ok,t11311_ok]
  decide +kernel
def t3591 : CertTree := (.branch false t11300 [(1,t11301),(5,t11302),(6,t11303),(7,t11304),(8,t11305)])
theorem t3591_ok : checkTreeNode 11 72 6 [1,0,5,3,4,0,0,0,0,2] [] [] t3591 = true := by
  dsimp only [t3591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11300_ok,t11301_ok,t11302_ok,t11303_ok,t11304_ok,t11305_ok]
  decide +kernel
def t3590 : CertTree := (.advance 0 2 t11299)
theorem t3590_ok : checkTreeNode 11 72 6 [1,5,0,3,4,0,0,0,0,2] [] [] t3590 = true := by
  dsimp only [t3590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11299_ok]
  decide +kernel
def t3589 : CertTree := (.dual 9999 [(1304,p 0x2aaaa88e62863105922082),(435,p 0x2a99e68c628631048a1082),(435,p 0x14948f18c60a1082)] [])
theorem t3589_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,0,0,2] [5] [] t3589 = true := by
  decide +kernel
end Pure11L72
