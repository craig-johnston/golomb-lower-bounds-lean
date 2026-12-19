import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230584 : CertTree := (.conflictDup 3 7 7 9)
theorem t230584_ok : checkTreeNode 11 72 20 [1,5,9,3,13,7,4,19,8,2] [] [] t230584 = true := by
  decide +kernel
def t230583 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t230583_ok : checkTreeNode 11 72 20 [1,5,9,3,13,7,4,0,8,2] [19] [] t230583 = true := by
  decide +kernel
def t230437 : CertTree := (.branch false t230583 [(7,t230584)])
theorem t230437_ok : checkTreeNode 11 72 19 [1,5,9,3,13,7,4,0,8,2] [] [] t230437 = true := by
  dsimp only [t230437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230583_ok,t230584_ok]
  decide +kernel
def t230059 : CertTree := (.advance 0 4 t230437)
theorem t230059_ok : checkTreeNode 11 72 18 [1,5,9,3,13,7,4,0,8,2] [] [] t230059 = true := by
  dsimp only [t230059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230437_ok]
  decide +kernel
def t229136 : CertTree := (.advance 1 4 t230059)
theorem t229136_ok : checkTreeNode 11 72 17 [1,5,9,3,13,7,4,0,8,2] [] [] t229136 = true := by
  dsimp only [t229136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230059_ok]
  decide +kernel
def t229135 : CertTree := (.conflictDup 0 3 6 8)
theorem t229135_ok : checkTreeNode 11 72 17 [1,16,6,3,8,4,10,13,5,2] [] [] t229135 = true := by
  decide +kernel
def t229134 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t229134_ok : checkTreeNode 11 72 17 [1,0,6,3,8,4,10,13,5,2] [16] [] t229134 = true := by
  decide +kernel
def t226997 : CertTree := (.conflictDup 2 5 7 10)
theorem t226997_ok : checkTreeNode 11 72 16 [1,5,11,3,10,8,4,15,7,2] [] [] t226997 = true := by
  decide +kernel
def t226996 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226996_ok : checkTreeNode 11 72 16 [1,5,11,3,10,8,4,0,7,2] [15] [] t226996 = true := by
  decide +kernel
def t226995 : CertTree := (.advance 3 5 t229136)
theorem t226995_ok : checkTreeNode 11 72 16 [1,5,9,3,13,7,4,0,8,2] [] [] t226995 = true := by
  dsimp only [t226995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229136_ok]
  decide +kernel
def t226994 : CertTree := (.conflictDup 4 6 6 9)
theorem t226994_ok : checkTreeNode 11 72 16 [1,9,0,3,15,4,8,6,5,2] [] [] t226994 = true := by
  decide +kernel
def t226993 : CertTree := (.conflictDup 0 3 5 10)
theorem t226993_ok : checkTreeNode 11 72 16 [1,9,15,3,0,4,8,6,5,2] [] [] t226993 = true := by
  decide +kernel
def t226992 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t226992_ok : checkTreeNode 11 72 16 [1,9,0,3,0,4,8,6,5,2] [15] [] t226992 = true := by
  decide +kernel
def t226991 : CertTree := (.branch false t229134 [(1,t229135)])
theorem t226991_ok : checkTreeNode 11 72 16 [1,0,6,3,8,4,10,13,5,2] [] [] t226991 = true := by
  dsimp only [t226991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229134_ok,t229135_ok]
  decide +kernel
def t222877 : CertTree := (.branch false t226996 [(7,t226997)])
theorem t222877_ok : checkTreeNode 11 72 15 [1,5,11,3,10,8,4,0,7,2] [] [] t222877 = true := by
  dsimp only [t222877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226996_ok,t226997_ok]
  decide +kernel
def t222876 : CertTree := (.advance 0 3 t226995)
theorem t222876_ok : checkTreeNode 11 72 15 [1,5,9,3,13,7,4,0,8,2] [] [] t222876 = true := by
  dsimp only [t222876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226995_ok]
  decide +kernel
def t222875 : CertTree := (.branch false t226992 [(2,t226993),(4,t226994)])
theorem t222875_ok : checkTreeNode 11 72 15 [1,9,0,3,0,4,8,6,5,2] [] [] t222875 = true := by
  dsimp only [t222875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226992_ok,t226993_ok,t226994_ok]
  decide +kernel
def t222874 : CertTree := (.conflictDup 4 7 7 9)
theorem t222874_ok : checkTreeNode 11 72 15 [1,0,8,3,9,4,6,14,5,2] [] [] t222874 = true := by
  decide +kernel
def t222873 : CertTree := (.conflictDup 1 3 3 7)
theorem t222873_ok : checkTreeNode 11 72 15 [1,14,8,3,9,4,6,0,5,2] [] [] t222873 = true := by
  decide +kernel
def t222872 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t222872_ok : checkTreeNode 11 72 15 [1,0,8,3,9,4,6,0,5,2] [14] [] t222872 = true := by
  decide +kernel
def t222871 : CertTree := (.conflictDup 2 6 7 10)
theorem t222871_ok : checkTreeNode 11 72 15 [1,0,8,3,6,4,12,14,5,2] [] [] t222871 = true := by
  decide +kernel
def t222870 : CertTree := (.conflictDup 1 3 4 7)
theorem t222870_ok : checkTreeNode 11 72 15 [1,14,8,3,6,4,12,0,5,2] [] [] t222870 = true := by
  decide +kernel
def t222869 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t222869_ok : checkTreeNode 11 72 15 [1,0,8,3,6,4,12,0,5,2] [14] [] t222869 = true := by
  decide +kernel
def t222868 : CertTree := (.advance 3 6 t226991)
theorem t222868_ok : checkTreeNode 11 72 15 [1,0,6,3,8,4,10,13,5,2] [] [] t222868 = true := by
  dsimp only [t222868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226991_ok]
  decide +kernel
def t213259 : CertTree := (.conflictDup 0 4 7 9)
theorem t213259_ok : checkTreeNode 11 72 14 [1,11,5,3,0,6,4,13,7,2] [] [] t213259 = true := by
  decide +kernel
def t213258 : CertTree := (.conflictDup 1 4 4 6)
theorem t213258_ok : checkTreeNode 11 72 14 [1,11,5,3,13,6,4,0,7,2] [] [] t213258 = true := by
  decide +kernel
def t213257 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t213257_ok : checkTreeNode 11 72 14 [1,11,5,3,0,6,4,0,7,2] [13] [] t213257 = true := by
  decide +kernel
def t213256 : CertTree := (.conflictDup 4 6 7 10)
theorem t213256_ok : checkTreeNode 11 72 14 [1,0,5,3,6,13,4,7,10,2] [] [] t213256 = true := by
  decide +kernel
def t213255 : CertTree := (.conflictDup 0 3 7 10)
theorem t213255_ok : checkTreeNode 11 72 14 [1,13,5,3,6,0,4,7,10,2] [] [] t213255 = true := by
  decide +kernel
def t213254 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t213254_ok : checkTreeNode 11 72 14 [1,0,5,3,6,0,4,7,10,2] [13] [] t213254 = true := by
  decide +kernel
def t213253 : CertTree := (.advance 2 4 t222877)
theorem t213253_ok : checkTreeNode 11 72 14 [1,5,11,3,10,8,4,0,7,2] [] [] t213253 = true := by
  dsimp only [t213253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222877_ok]
  decide +kernel
def t213252 : CertTree := (.conflictDup 5 7 7 10)
theorem t213252_ok : checkTreeNode 11 72 14 [1,5,0,3,9,13,4,7,8,2] [] [] t213252 = true := by
  decide +kernel
def t213251 : CertTree := (.conflictDup 1 4 6 10)
theorem t213251_ok : checkTreeNode 11 72 14 [1,5,13,3,9,0,4,7,8,2] [] [] t213251 = true := by
  decide +kernel
def t213250 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t213250_ok : checkTreeNode 11 72 14 [1,5,0,3,9,0,4,7,8,2] [13] [] t213250 = true := by
  decide +kernel
def t213249 : CertTree := (.conflictDup 3 7 7 10)
theorem t213249_ok : checkTreeNode 11 72 14 [1,5,0,3,9,7,4,13,8,2] [] [] t213249 = true := by
  decide +kernel
def t213248 : CertTree := (.conflictDup 2 4 4 6)
theorem t213248_ok : checkTreeNode 11 72 14 [1,5,13,3,9,7,4,0,8,2] [] [] t213248 = true := by
  decide +kernel
def t213247 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t213247_ok : checkTreeNode 11 72 14 [1,5,0,3,9,7,4,0,8,2] [13] [] t213247 = true := by
  decide +kernel
def t213246 : CertTree := (.conflictDup 1 4 6 8)
theorem t213246_ok : checkTreeNode 11 72 14 [1,5,9,3,0,7,4,13,8,2] [] [] t213246 = true := by
  decide +kernel
def t213245 : CertTree := (.advance 1 3 t222876)
theorem t213245_ok : checkTreeNode 11 72 14 [1,5,9,3,13,7,4,0,8,2] [] [] t213245 = true := by
  dsimp only [t213245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222876_ok]
  decide +kernel
def t213244 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t213244_ok : checkTreeNode 11 72 14 [1,5,9,3,0,7,4,0,8,2] [13] [] t213244 = true := by
  decide +kernel
def t213243 : CertTree := (.conflictDup 5 7 7 9)
theorem t213243_ok : checkTreeNode 11 72 14 [1,5,0,3,7,13,4,8,9,2] [] [] t213243 = true := by
  decide +kernel
def t213242 : CertTree := (.conflictDup 0 3 7 10)
theorem t213242_ok : checkTreeNode 11 72 14 [1,5,13,3,7,0,4,8,9,2] [] [] t213242 = true := by
  decide +kernel
def t213241 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t213241_ok : checkTreeNode 11 72 14 [1,5,0,3,7,0,4,8,9,2] [13] [] t213241 = true := by
  decide +kernel
def t213240 : CertTree := (.conflictDup 3 7 7 9)
theorem t213240_ok : checkTreeNode 11 72 14 [1,5,0,3,7,8,4,13,9,2] [] [] t213240 = true := by
  decide +kernel
def t213239 : CertTree := (.conflictDup 0 3 4 7)
theorem t213239_ok : checkTreeNode 11 72 14 [1,5,13,3,7,8,4,0,9,2] [] [] t213239 = true := by
  decide +kernel
def t213238 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t213238_ok : checkTreeNode 11 72 14 [1,5,0,3,7,8,4,0,9,2] [13] [] t213238 = true := by
  decide +kernel
def t213237 : CertTree := (.advance 6 8 t222875)
theorem t213237_ok : checkTreeNode 11 72 14 [1,9,0,3,0,4,8,6,5,2] [] [] t213237 = true := by
  dsimp only [t213237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222875_ok]
  decide +kernel
def t213236 : CertTree := (.branch false t222872 [(1,t222873),(7,t222874)])
theorem t213236_ok : checkTreeNode 11 72 14 [1,0,8,3,9,4,6,0,5,2] [] [] t213236 = true := by
  dsimp only [t213236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222872_ok,t222873_ok,t222874_ok]
  decide +kernel
def t213235 : CertTree := (.branch false t222869 [(1,t222870),(7,t222871)])
theorem t213235_ok : checkTreeNode 11 72 14 [1,0,8,3,6,4,12,0,5,2] [] [] t213235 = true := by
  dsimp only [t213235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222869_ok,t222870_ok,t222871_ok]
  decide +kernel
def t213234 : CertTree := (.conflictDup 0 4 7 10)
theorem t213234_ok : checkTreeNode 11 72 14 [1,10,6,3,0,4,8,13,5,2] [] [] t213234 = true := by
  decide +kernel
def t213233 : CertTree := (.conflictDup 0 3 4 6)
theorem t213233_ok : checkTreeNode 11 72 14 [1,10,6,3,13,4,8,0,5,2] [] [] t213233 = true := by
  decide +kernel
def t213232 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72903146)] [])
theorem t213232_ok : checkTreeNode 11 72 14 [1,10,6,3,0,4,8,0,5,2] [13] [] t213232 = true := by
  decide +kernel
def t213231 : CertTree := (.advance 5 7 t222868)
theorem t213231_ok : checkTreeNode 11 72 14 [1,0,6,3,8,4,10,13,5,2] [] [] t213231 = true := by
  dsimp only [t213231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222868_ok]
  decide +kernel
def t213230 : CertTree := (.conflictDup 0 2 5 7)
theorem t213230_ok : checkTreeNode 11 72 14 [1,13,6,3,8,4,10,0,5,2] [] [] t213230 = true := by
  decide +kernel
def t213229 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213229_ok : checkTreeNode 11 72 14 [1,0,6,3,8,4,10,0,5,2] [13] [] t213229 = true := by
  decide +kernel
def t194288 : CertTree := (.conflictDup 2 5 7 10)
theorem t194288_ok : checkTreeNode 11 72 13 [1,0,5,3,12,6,4,11,7,2] [] [] t194288 = true := by
  decide +kernel
def t194287 : CertTree := (.conflictDup 1 4 7 10)
theorem t194287_ok : checkTreeNode 11 72 13 [1,12,5,3,0,6,4,11,7,2] [] [] t194287 = true := by
  decide +kernel
def t194286 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194286_ok : checkTreeNode 11 72 13 [1,0,5,3,0,6,4,11,7,2] [12] [] t194286 = true := by
  decide +kernel
def t194285 : CertTree := (.conflictDup 4 7 7 10)
theorem t194285_ok : checkTreeNode 11 72 13 [1,0,5,3,11,6,4,12,7,2] [] [] t194285 = true := by
  decide +kernel
def t194284 : CertTree := (.conflictDup 0 4 4 7)
theorem t194284_ok : checkTreeNode 11 72 13 [1,12,5,3,11,6,4,0,7,2] [] [] t194284 = true := by
  decide +kernel
def t194283 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194283_ok : checkTreeNode 11 72 13 [1,0,5,3,11,6,4,0,7,2] [12] [] t194283 = true := by
  decide +kernel
def t194282 : CertTree := (.branch false t213257 [(4,t213258),(7,t213259)])
theorem t194282_ok : checkTreeNode 11 72 13 [1,11,5,3,0,6,4,0,7,2] [] [] t194282 = true := by
  dsimp only [t194282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213257_ok,t213258_ok,t213259_ok]
  decide +kernel
def t194281 : CertTree := (.branch false t213254 [(1,t213255),(5,t213256)])
theorem t194281_ok : checkTreeNode 11 72 13 [1,0,5,3,6,0,4,7,10,2] [] [] t194281 = true := by
  dsimp only [t194281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213254_ok,t213255_ok,t213256_ok]
  decide +kernel
def t194280 : CertTree := (.advance 3 5 t213253)
theorem t194280_ok : checkTreeNode 11 72 13 [1,5,11,3,10,8,4,0,7,2] [] [] t194280 = true := by
  dsimp only [t194280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213253_ok]
  decide +kernel
def t194279 : CertTree := (.conflictDup 3 6 6 10)
theorem t194279_ok : checkTreeNode 11 72 13 [1,5,0,3,8,12,4,10,7,2] [] [] t194279 = true := by
  decide +kernel
def t194278 : CertTree := (.conflictDup 1 3 7 9)
theorem t194278_ok : checkTreeNode 11 72 13 [1,5,12,3,8,0,4,10,7,2] [] [] t194278 = true := by
  decide +kernel
def t194277 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t194277_ok : checkTreeNode 11 72 13 [1,5,0,3,8,0,4,10,7,2] [12] [] t194277 = true := by
  decide +kernel
def t194276 : CertTree := (.conflictDup 3 6 7 10)
theorem t194276_ok : checkTreeNode 11 72 13 [1,5,0,3,8,10,4,12,7,2] [] [] t194276 = true := by
  decide +kernel
def t194275 : CertTree := (.conflictDup 0 3 4 6)
theorem t194275_ok : checkTreeNode 11 72 13 [1,5,12,3,8,10,4,0,7,2] [] [] t194275 = true := by
  decide +kernel
def t194274 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t194274_ok : checkTreeNode 11 72 13 [1,5,0,3,8,10,4,0,7,2] [12] [] t194274 = true := by
  decide +kernel
def t194273 : CertTree := (.conflictDup 2 5 7 10)
theorem t194273_ok : checkTreeNode 11 72 13 [1,5,10,3,8,0,4,12,7,2] [] [] t194273 = true := by
  decide +kernel
def t194272 : CertTree := (.conflictDup 0 3 5 7)
theorem t194272_ok : checkTreeNode 11 72 13 [1,5,10,3,8,12,4,0,7,2] [] [] t194272 = true := by
  decide +kernel
def t194271 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194271_ok : checkTreeNode 11 72 13 [1,5,10,3,8,0,4,0,7,2] [12] [] t194271 = true := by
  decide +kernel
def t194270 : CertTree := (.conflictDup 3 5 7 9)
theorem t194270_ok : checkTreeNode 11 72 13 [1,5,0,3,12,9,4,7,8,2] [] [] t194270 = true := by
  decide +kernel
def t194269 : CertTree := (.conflictDup 1 3 7 10)
theorem t194269_ok : checkTreeNode 11 72 13 [1,5,12,3,0,9,4,7,8,2] [] [] t194269 = true := by
  decide +kernel
def t194268 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t194268_ok : checkTreeNode 11 72 13 [1,5,0,3,0,9,4,7,8,2] [12] [] t194268 = true := by
  decide +kernel
def t194267 : CertTree := (.branch false t213250 [(2,t213251),(5,t213252)])
theorem t194267_ok : checkTreeNode 11 72 13 [1,5,0,3,9,0,4,7,8,2] [] [] t194267 = true := by
  dsimp only [t194267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213250_ok,t213251_ok,t213252_ok]
  decide +kernel
def t194266 : CertTree := (.conflictDup 4 6 7 10)
theorem t194266_ok : checkTreeNode 11 72 13 [1,5,0,3,12,7,4,9,8,2] [] [] t194266 = true := by
  decide +kernel
def t194265 : CertTree := (.conflictDup 1 3 7 9)
theorem t194265_ok : checkTreeNode 11 72 13 [1,5,12,3,0,7,4,9,8,2] [] [] t194265 = true := by
  decide +kernel
def t194264 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t194264_ok : checkTreeNode 11 72 13 [1,5,0,3,0,7,4,9,8,2] [12] [] t194264 = true := by
  decide +kernel
def t194263 : CertTree := (.branch false t213247 [(2,t213248),(7,t213249)])
theorem t194263_ok : checkTreeNode 11 72 13 [1,5,0,3,9,7,4,0,8,2] [] [] t194263 = true := by
  dsimp only [t194263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213247_ok,t213248_ok,t213249_ok]
  decide +kernel
def t194262 : CertTree := (.branch false t213244 [(4,t213245),(7,t213246)])
theorem t194262_ok : checkTreeNode 11 72 13 [1,5,9,3,0,7,4,0,8,2] [] [] t194262 = true := by
  dsimp only [t194262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213244_ok,t213245_ok,t213246_ok]
  decide +kernel
def t194261 : CertTree := (.branch false t213241 [(2,t213242),(5,t213243)])
theorem t194261_ok : checkTreeNode 11 72 13 [1,5,0,3,7,0,4,8,9,2] [] [] t194261 = true := by
  dsimp only [t194261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213241_ok,t213242_ok,t213243_ok]
  decide +kernel
def t194260 : CertTree := (.branch false t213238 [(2,t213239),(7,t213240)])
theorem t194260_ok : checkTreeNode 11 72 13 [1,5,0,3,7,8,4,0,9,2] [] [] t194260 = true := by
  dsimp only [t194260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213238_ok,t213239_ok,t213240_ok]
  decide +kernel
def t194259 : CertTree := (.advance 7 10 t213237)
theorem t194259_ok : checkTreeNode 11 72 13 [1,9,0,3,0,4,8,6,5,2] [] [] t194259 = true := by
  dsimp only [t194259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213237_ok]
  decide +kernel
def t194258 : CertTree := (.conflictDup 4 6 6 8)
theorem t194258_ok : checkTreeNode 11 72 13 [1,8,0,3,12,4,10,6,5,2] [] [] t194258 = true := by
  decide +kernel
def t194257 : CertTree := (.conflictDup 1 4 6 10)
theorem t194257_ok : checkTreeNode 11 72 13 [1,8,12,3,0,4,10,6,5,2] [] [] t194257 = true := by
  decide +kernel
def t194256 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t194256_ok : checkTreeNode 11 72 13 [1,8,0,3,0,4,10,6,5,2] [12] [] t194256 = true := by
  decide +kernel
def t194255 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t194255_ok : checkTreeNode 11 72 13 [1,8,0,3,0,4,12,6,5,2] [10] [] t194255 = true := by
  decide +kernel
def t194254 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194254_ok : checkTreeNode 11 72 13 [1,8,0,3,12,4,0,6,5,2] [10] [] t194254 = true := by
  decide +kernel
def t194253 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t194253_ok : checkTreeNode 11 72 13 [1,8,12,3,0,4,0,6,5,2] [10] [] t194253 = true := by
  decide +kernel
def t194252 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t194252_ok : checkTreeNode 11 72 13 [1,8,0,3,0,4,0,6,5,2] [12,10] [] t194252 = true := by
  decide +kernel
def t194251 : CertTree := (.conflictDup 4 6 7 10)
theorem t194251_ok : checkTreeNode 11 72 13 [1,0,8,3,12,4,6,9,5,2] [] [] t194251 = true := by
  decide +kernel
def t194250 : CertTree := (.conflictDup 1 3 6 9)
theorem t194250_ok : checkTreeNode 11 72 13 [1,12,8,3,0,4,6,9,5,2] [] [] t194250 = true := by
  decide +kernel
def t194249 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t194249_ok : checkTreeNode 11 72 13 [1,0,8,3,0,4,6,9,5,2] [12] [] t194249 = true := by
  decide +kernel
def t194248 : CertTree := (.advance 4 6 t213236)
theorem t194248_ok : checkTreeNode 11 72 13 [1,0,8,3,9,4,6,0,5,2] [] [] t194248 = true := by
  dsimp only [t194248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213236_ok]
  decide +kernel
def t194247 : CertTree := (.conflictDup 4 6 7 9)
theorem t194247_ok : checkTreeNode 11 72 13 [1,8,0,3,12,4,6,11,5,2] [] [] t194247 = true := by
  decide +kernel
def t194246 : CertTree := (.conflictDup 0 4 6 10)
theorem t194246_ok : checkTreeNode 11 72 13 [1,8,12,3,0,4,6,11,5,2] [] [] t194246 = true := by
  decide +kernel
def t194245 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t194245_ok : checkTreeNode 11 72 13 [1,8,0,3,0,4,6,11,5,2] [12] [] t194245 = true := by
  decide +kernel
def t194244 : CertTree := (.conflictDup 3 6 6 8)
theorem t194244_ok : checkTreeNode 11 72 13 [1,8,0,3,11,4,6,12,5,2] [] [] t194244 = true := by
  decide +kernel
def t194243 : CertTree := (.conflictDup 0 3 4 7)
theorem t194243_ok : checkTreeNode 11 72 13 [1,8,12,3,11,4,6,0,5,2] [] [] t194243 = true := by
  decide +kernel
def t194242 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t194242_ok : checkTreeNode 11 72 13 [1,8,0,3,11,4,6,0,5,2] [12] [] t194242 = true := by
  decide +kernel
def t194241 : CertTree := (.conflictDup 1 3 7 10)
theorem t194241_ok : checkTreeNode 11 72 13 [1,8,11,3,0,4,6,12,5,2] [] [] t194241 = true := by
  decide +kernel
def t194240 : CertTree := (.conflictDup 1 4 4 7)
theorem t194240_ok : checkTreeNode 11 72 13 [1,8,11,3,12,4,6,0,5,2] [] [] t194240 = true := by
  decide +kernel
def t194239 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72903146)] [])
theorem t194239_ok : checkTreeNode 11 72 13 [1,8,11,3,0,4,6,0,5,2] [12] [] t194239 = true := by
  decide +kernel
def t194238 : CertTree := (.conflictDup 2 5 7 9)
theorem t194238_ok : checkTreeNode 11 72 13 [1,0,8,3,6,4,0,12,5,2] [] [] t194238 = true := by
  decide +kernel
def t194237 : CertTree := (.advance 3 6 t213235)
theorem t194237_ok : checkTreeNode 11 72 13 [1,0,8,3,6,4,12,0,5,2] [] [] t194237 = true := by
  dsimp only [t194237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213235_ok]
  decide +kernel
def t194236 : CertTree := (.conflictDup 0 2 3 6)
theorem t194236_ok : checkTreeNode 11 72 13 [1,12,8,3,6,4,0,0,5,2] [] [] t194236 = true := by
  decide +kernel
def t194235 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t194235_ok : checkTreeNode 11 72 13 [1,0,8,3,6,4,0,0,5,2] [12] [] t194235 = true := by
  decide +kernel
def t194234 : CertTree := (.conflictDup 0 4 6 8)
theorem t194234_ok : checkTreeNode 11 72 13 [1,10,6,3,0,4,12,8,5,2] [] [] t194234 = true := by
  decide +kernel
def t194233 : CertTree := (.conflictDup 3 5 7 10)
theorem t194233_ok : checkTreeNode 11 72 13 [1,10,6,3,12,4,0,8,5,2] [] [] t194233 = true := by
  decide +kernel
def t194232 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t194232_ok : checkTreeNode 11 72 13 [1,10,6,3,0,4,0,8,5,2] [12] [] t194232 = true := by
  decide +kernel
def t194231 : CertTree := (.branch false t213232 [(4,t213233),(7,t213234)])
theorem t194231_ok : checkTreeNode 11 72 13 [1,10,6,3,0,4,8,0,5,2] [] [] t194231 = true := by
  dsimp only [t194231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213232_ok,t213233_ok,t213234_ok]
  decide +kernel
def t194230 : CertTree := (.branch false t213229 [(1,t213230),(7,t213231)])
theorem t194230_ok : checkTreeNode 11 72 13 [1,0,6,3,8,4,10,0,5,2] [] [] t194230 = true := by
  dsimp only [t194230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213229_ok,t213230_ok,t213231_ok]
  decide +kernel
def t165404 : CertTree := (.conflictDup 5 7 7 10)
theorem t165404_ok : checkTreeNode 11 72 12 [1,0,5,3,0,11,4,6,7,2] [] [] t165404 = true := by
  decide +kernel
def t165403 : CertTree := (.conflictDup 2 5 6 10)
theorem t165403_ok : checkTreeNode 11 72 12 [1,0,5,3,11,0,4,6,7,2] [] [] t165403 = true := by
  decide +kernel
def t165402 : CertTree := (.conflictDup 1 4 6 10)
theorem t165402_ok : checkTreeNode 11 72 12 [1,11,5,3,0,0,4,6,7,2] [] [] t165402 = true := by
  decide +kernel
def t165401 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t165401_ok : checkTreeNode 11 72 12 [1,0,5,3,0,0,4,6,7,2] [11] [] t165401 = true := by
  decide +kernel
def t165400 : CertTree := (.branch false t194286 [(1,t194287),(4,t194288)])
theorem t165400_ok : checkTreeNode 11 72 12 [1,0,5,3,0,6,4,11,7,2] [] [] t165400 = true := by
  dsimp only [t165400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194286_ok,t194287_ok,t194288_ok]
  decide +kernel
def t165399 : CertTree := (.branch false t194283 [(1,t194284),(7,t194285)])
theorem t165399_ok : checkTreeNode 11 72 12 [1,0,5,3,11,6,4,0,7,2] [] [] t165399 = true := by
  dsimp only [t165399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194283_ok,t194284_ok,t194285_ok]
  decide +kernel
def t165398 : CertTree := (.advance 0 2 t194282)
theorem t165398_ok : checkTreeNode 11 72 12 [1,11,5,3,0,6,4,0,7,2] [] [] t165398 = true := by
  dsimp only [t165398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194282_ok]
  decide +kernel
def t165397 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t165397_ok : checkTreeNode 11 72 12 [1,0,5,3,0,6,4,0,7,2] [11] [] t165397 = true := by
  decide +kernel
def t165396 : CertTree := (.advance 8 10 t194281)
theorem t165396_ok : checkTreeNode 11 72 12 [1,0,5,3,6,0,4,7,10,2] [] [] t165396 = true := by
  dsimp only [t165396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194281_ok]
  decide +kernel
def t165395 : CertTree := (.conflictDup 4 6 6 10)
theorem t165395_ok : checkTreeNode 11 72 12 [1,5,0,3,11,10,4,8,7,2] [] [] t165395 = true := by
  decide +kernel
def t165394 : CertTree := (.conflictDup 0 3 7 10)
theorem t165394_ok : checkTreeNode 11 72 12 [1,5,11,3,0,10,4,8,7,2] [] [] t165394 = true := by
  decide +kernel
def t165393 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t165393_ok : checkTreeNode 11 72 12 [1,5,0,3,0,10,4,8,7,2] [11] [] t165393 = true := by
  decide +kernel
def t165392 : CertTree := (.conflictDup 5 7 7 9)
theorem t165392_ok : checkTreeNode 11 72 12 [1,5,0,3,10,11,4,8,7,2] [] [] t165392 = true := by
  decide +kernel
def t165391 : CertTree := (.conflictDup 0 3 7 10)
theorem t165391_ok : checkTreeNode 11 72 12 [1,5,11,3,10,0,4,8,7,2] [] [] t165391 = true := by
  decide +kernel
def t165390 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t165390_ok : checkTreeNode 11 72 12 [1,5,0,3,10,0,4,8,7,2] [11] [] t165390 = true := by
  decide +kernel
def t165389 : CertTree := (.conflictDup 4 6 7 10)
theorem t165389_ok : checkTreeNode 11 72 12 [1,5,0,3,11,8,4,10,7,2] [] [] t165389 = true := by
  decide +kernel
def t165388 : CertTree := (.conflictDup 1 4 7 10)
theorem t165388_ok : checkTreeNode 11 72 12 [1,5,11,3,0,8,4,10,7,2] [] [] t165388 = true := by
  decide +kernel
def t165387 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t165387_ok : checkTreeNode 11 72 12 [1,5,0,3,0,8,4,10,7,2] [11] [] t165387 = true := by
  decide +kernel
def t165386 : CertTree := (.conflictDup 4 6 7 9)
theorem t165386_ok : checkTreeNode 11 72 12 [1,5,0,3,10,8,4,11,7,2] [] [] t165386 = true := by
  decide +kernel
def t165385 : CertTree := (.advance 5 7 t194280)
theorem t165385_ok : checkTreeNode 11 72 12 [1,5,11,3,10,8,4,0,7,2] [] [] t165385 = true := by
  dsimp only [t165385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194280_ok]
  decide +kernel
def t165384 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t165384_ok : checkTreeNode 11 72 12 [1,5,0,3,10,8,4,0,7,2] [11] [] t165384 = true := by
  decide +kernel
def t165383 : CertTree := (.conflictDup 1 4 7 9)
theorem t165383_ok : checkTreeNode 11 72 12 [1,5,10,3,0,8,4,11,7,2] [] [] t165383 = true := by
  decide +kernel
def t165382 : CertTree := (.conflictDup 0 4 4 6)
theorem t165382_ok : checkTreeNode 11 72 12 [1,5,10,3,11,8,4,0,7,2] [] [] t165382 = true := by
  decide +kernel
def t165381 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t165381_ok : checkTreeNode 11 72 12 [1,5,10,3,0,8,4,0,7,2] [11] [] t165381 = true := by
  decide +kernel
def t165380 : CertTree := (.branch false t194277 [(2,t194278),(5,t194279)])
theorem t165380_ok : checkTreeNode 11 72 12 [1,5,0,3,8,0,4,10,7,2] [] [] t165380 = true := by
  dsimp only [t165380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194277_ok,t194278_ok,t194279_ok]
  decide +kernel
def t165379 : CertTree := (.branch false t194274 [(2,t194275),(7,t194276)])
theorem t165379_ok : checkTreeNode 11 72 12 [1,5,0,3,8,10,4,0,7,2] [] [] t165379 = true := by
  dsimp only [t165379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194274_ok,t194275_ok,t194276_ok]
  decide +kernel
def t165378 : CertTree := (.branch false t194271 [(5,t194272),(7,t194273)])
theorem t165378_ok : checkTreeNode 11 72 12 [1,5,10,3,8,0,4,0,7,2] [] [] t165378 = true := by
  dsimp only [t165378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194271_ok,t194272_ok,t194273_ok]
  decide +kernel
def t165377 : CertTree := (.branch false t194268 [(2,t194269),(4,t194270)])
theorem t165377_ok : checkTreeNode 11 72 12 [1,5,0,3,0,9,4,7,8,2] [] [] t165377 = true := by
  dsimp only [t165377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194268_ok,t194269_ok,t194270_ok]
  decide +kernel
def t165376 : CertTree := (.advance 3 5 t194267)
theorem t165376_ok : checkTreeNode 11 72 12 [1,5,0,3,9,0,4,7,8,2] [] [] t165376 = true := by
  dsimp only [t165376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194267_ok]
  decide +kernel
def t165375 : CertTree := (.branch false t194264 [(2,t194265),(4,t194266)])
theorem t165375_ok : checkTreeNode 11 72 12 [1,5,0,3,0,7,4,9,8,2] [] [] t165375 = true := by
  dsimp only [t165375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194264_ok,t194265_ok,t194266_ok]
  decide +kernel
def t165374 : CertTree := (.advance 3 5 t194263)
theorem t165374_ok : checkTreeNode 11 72 12 [1,5,0,3,9,7,4,0,8,2] [] [] t165374 = true := by
  dsimp only [t165374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194263_ok]
  decide +kernel
def t165373 : CertTree := (.advance 2 4 t194262)
theorem t165373_ok : checkTreeNode 11 72 12 [1,5,9,3,0,7,4,0,8,2] [] [] t165373 = true := by
  dsimp only [t165373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194262_ok]
  decide +kernel
def t165372 : CertTree := (.advance 6 8 t194261)
theorem t165372_ok : checkTreeNode 11 72 12 [1,5,0,3,7,0,4,8,9,2] [] [] t165372 = true := by
  dsimp only [t165372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194261_ok]
  decide +kernel
def t165371 : CertTree := (.conflictDup 5 7 8 10)
theorem t165371_ok : checkTreeNode 11 72 12 [1,5,0,3,7,9,4,8,11,2] [] [] t165371 = true := by
  decide +kernel
def t165370 : CertTree := (.conflictDup 2 5 5 8)
theorem t165370_ok : checkTreeNode 11 72 12 [1,5,11,3,7,9,4,8,0,2] [] [] t165370 = true := by
  decide +kernel
def t165369 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165369_ok : checkTreeNode 11 72 12 [1,5,0,3,7,9,4,8,0,2] [11] [] t165369 = true := by
  decide +kernel
def t165368 : CertTree := (.advance 5 7 t194260)
theorem t165368_ok : checkTreeNode 11 72 12 [1,5,0,3,7,8,4,0,9,2] [] [] t165368 = true := by
  dsimp only [t165368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194260_ok]
  decide +kernel
def t165367 : CertTree := (.conflictDup 6 8 8 10)
theorem t165367_ok : checkTreeNode 11 72 12 [1,5,0,3,7,8,4,9,11,2] [] [] t165367 = true := by
  decide +kernel
def t165366 : CertTree := (.conflictDup 2 5 5 8)
theorem t165366_ok : checkTreeNode 11 72 12 [1,5,11,3,7,8,4,9,0,2] [] [] t165366 = true := by
  decide +kernel
def t165365 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165365_ok : checkTreeNode 11 72 12 [1,5,0,3,7,8,4,9,0,2] [11] [] t165365 = true := by
  decide +kernel
def t165364 : CertTree := (.advance 5 7 t194259)
theorem t165364_ok : checkTreeNode 11 72 12 [1,9,0,3,0,4,8,6,5,2] [] [] t165364 = true := by
  dsimp only [t165364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194259_ok]
  decide +kernel
def t165363 : CertTree := (.branch false t194256 [(2,t194257),(4,t194258)])
theorem t165363_ok : checkTreeNode 11 72 12 [1,8,0,3,0,4,10,6,5,2] [] [] t165363 = true := by
  dsimp only [t165363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194256_ok,t194257_ok,t194258_ok]
  decide +kernel
def t165362 : CertTree := (.branch false t194252 [(2,t194253),(4,t194254),(6,t194255)])
theorem t165362_ok : checkTreeNode 11 72 12 [1,8,0,3,0,4,0,6,5,2] [10] [] t165362 = true := by
  dsimp only [t165362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194252_ok,t194253_ok,t194254_ok,t194255_ok]
  decide +kernel
def t165361 : CertTree := (.branch false t194249 [(1,t194250),(4,t194251)])
theorem t165361_ok : checkTreeNode 11 72 12 [1,0,8,3,0,4,6,9,5,2] [] [] t165361 = true := by
  dsimp only [t165361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194249_ok,t194250_ok,t194251_ok]
  decide +kernel
def t165360 : CertTree := (.advance 3 5 t194248)
theorem t165360_ok : checkTreeNode 11 72 12 [1,0,8,3,9,4,6,0,5,2] [] [] t165360 = true := by
  dsimp only [t165360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194248_ok]
  decide +kernel
def t165359 : CertTree := (.branch false t194245 [(2,t194246),(4,t194247)])
theorem t165359_ok : checkTreeNode 11 72 12 [1,8,0,3,0,4,6,11,5,2] [] [] t165359 = true := by
  dsimp only [t165359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194245_ok,t194246_ok,t194247_ok]
  decide +kernel
def t165358 : CertTree := (.branch false t194242 [(2,t194243),(7,t194244)])
theorem t165358_ok : checkTreeNode 11 72 12 [1,8,0,3,11,4,6,0,5,2] [] [] t165358 = true := by
  dsimp only [t165358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194242_ok,t194243_ok,t194244_ok]
  decide +kernel
def t165357 : CertTree := (.branch false t194239 [(4,t194240),(7,t194241)])
theorem t165357_ok : checkTreeNode 11 72 12 [1,8,11,3,0,4,6,0,5,2] [] [] t165357 = true := by
  dsimp only [t165357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194239_ok,t194240_ok,t194241_ok]
  decide +kernel
def t165356 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t165356_ok : checkTreeNode 11 72 12 [1,8,0,3,0,4,6,0,5,2] [11] [] t165356 = true := by
  decide +kernel
def t165355 : CertTree := (.conflictDup 4 7 7 10)
theorem t165355_ok : checkTreeNode 11 72 12 [1,0,0,3,6,4,8,11,5,2] [] [] t165355 = true := by
  decide +kernel
def t165354 : CertTree := (.dual 20 [(1,p 0xa94838a418520a29041a3082),(5,p 0x21080a1082)] [])
theorem t165354_ok : checkTreeNode 11 72 12 [1,0,11,3,6,4,8,0,5,2] [] [] t165354 = true := by
  decide +kernel
def t165353 : CertTree := (.conflictDup 0 2 5 7)
theorem t165353_ok : checkTreeNode 11 72 12 [1,11,0,3,6,4,8,0,5,2] [] [] t165353 = true := by
  decide +kernel
def t165352 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t165352_ok : checkTreeNode 11 72 12 [1,0,0,3,6,4,8,0,5,2] [11] [] t165352 = true := by
  decide +kernel
def t165351 : CertTree := (.branch false t194235 [(1,t194236),(6,t194237),(7,t194238)])
theorem t165351_ok : checkTreeNode 11 72 12 [1,0,8,3,6,4,0,0,5,2] [] [] t165351 = true := by
  dsimp only [t165351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194235_ok,t194236_ok,t194237_ok,t194238_ok]
  decide +kernel
def t165350 : CertTree := (.conflictDup 4 6 7 10)
theorem t165350_ok : checkTreeNode 11 72 12 [1,0,6,3,11,4,10,8,5,2] [] [] t165350 = true := by
  decide +kernel
def t165349 : CertTree := (.conflictDup 0 3 6 8)
theorem t165349_ok : checkTreeNode 11 72 12 [1,11,6,3,0,4,10,8,5,2] [] [] t165349 = true := by
  decide +kernel
def t165348 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165348_ok : checkTreeNode 11 72 12 [1,0,6,3,0,4,10,8,5,2] [11] [] t165348 = true := by
  decide +kernel
def t165347 : CertTree := (.branch false t194232 [(4,t194233),(6,t194234)])
theorem t165347_ok : checkTreeNode 11 72 12 [1,10,6,3,0,4,0,8,5,2] [] [] t165347 = true := by
  dsimp only [t165347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194232_ok,t194233_ok,t194234_ok]
  decide +kernel
def t165346 : CertTree := (.conflictDup 4 6 7 9)
theorem t165346_ok : checkTreeNode 11 72 12 [1,0,6,3,11,4,8,10,5,2] [] [] t165346 = true := by
  decide +kernel
def t165345 : CertTree := (.conflictDup 1 3 7 10)
theorem t165345_ok : checkTreeNode 11 72 12 [1,11,6,3,0,4,8,10,5,2] [] [] t165345 = true := by
  decide +kernel
def t165344 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165344_ok : checkTreeNode 11 72 12 [1,0,6,3,0,4,8,10,5,2] [11] [] t165344 = true := by
  decide +kernel
def t165343 : CertTree := (.conflictDup 2 5 6 8)
theorem t165343_ok : checkTreeNode 11 72 12 [1,0,6,3,10,4,8,11,5,2] [] [] t165343 = true := by
  decide +kernel
def t165342 : CertTree := (.conflictDup 0 2 5 7)
theorem t165342_ok : checkTreeNode 11 72 12 [1,11,6,3,10,4,8,0,5,2] [] [] t165342 = true := by
  decide +kernel
def t165341 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165341_ok : checkTreeNode 11 72 12 [1,0,6,3,10,4,8,0,5,2] [11] [] t165341 = true := by
  decide +kernel
def t165340 : CertTree := (.advance 5 7 t194231)
theorem t165340_ok : checkTreeNode 11 72 12 [1,10,6,3,0,4,8,0,5,2] [] [] t165340 = true := by
  dsimp only [t165340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194231_ok]
  decide +kernel
def t165339 : CertTree := (.advance 4 6 t194230)
theorem t165339_ok : checkTreeNode 11 72 12 [1,0,6,3,8,4,10,0,5,2] [] [] t165339 = true := by
  dsimp only [t165339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194230_ok]
  decide +kernel
def t128807 : CertTree := (.branch false t165401 [(1,t165402),(4,t165403),(5,t165404)])
theorem t128807_ok : checkTreeNode 11 72 11 [1,0,5,3,0,0,4,6,7,2] [] [] t128807 = true := by
  dsimp only [t128807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165401_ok,t165402_ok,t165403_ok,t165404_ok]
  decide +kernel
def t128806 : CertTree := (.branch false t165397 [(1,t165398),(4,t165399),(7,t165400)])
theorem t128806_ok : checkTreeNode 11 72 11 [1,0,5,3,0,6,4,0,7,2] [] [] t128806 = true := by
  dsimp only [t128806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165397_ok,t165398_ok,t165399_ok,t165400_ok]
  decide +kernel
def t128805 : CertTree := (.advance 6 8 t165396)
theorem t128805_ok : checkTreeNode 11 72 11 [1,0,5,3,6,0,4,7,10,2] [] [] t128805 = true := by
  dsimp only [t128805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165396_ok]
  decide +kernel
def t128804 : CertTree := (.conflictDup 2 5 5 7)
theorem t128804_ok : checkTreeNode 11 72 11 [1,0,5,3,6,10,4,7,0,2] [] [] t128804 = true := by
  decide +kernel
def t128803 : CertTree := (.conflictDup 0 2 6 8)
theorem t128803_ok : checkTreeNode 11 72 11 [1,10,5,3,6,0,4,7,0,2] [] [] t128803 = true := by
  decide +kernel
def t128802 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t128802_ok : checkTreeNode 11 72 11 [1,0,5,3,6,0,4,7,0,2] [10] [] t128802 = true := by
  decide +kernel
def t128801 : CertTree := (.branch false t165393 [(2,t165394),(4,t165395)])
theorem t128801_ok : checkTreeNode 11 72 11 [1,5,0,3,0,10,4,8,7,2] [] [] t128801 = true := by
  dsimp only [t128801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165393_ok,t165394_ok,t165395_ok]
  decide +kernel
def t128800 : CertTree := (.branch false t165390 [(2,t165391),(5,t165392)])
theorem t128800_ok : checkTreeNode 11 72 11 [1,5,0,3,10,0,4,8,7,2] [] [] t128800 = true := by
  dsimp only [t128800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165390_ok,t165391_ok,t165392_ok]
  decide +kernel
def t128799 : CertTree := (.conflictDup 1 3 7 9)
theorem t128799_ok : checkTreeNode 11 72 11 [1,5,10,3,0,0,4,8,7,2] [] [] t128799 = true := by
  decide +kernel
def t128798 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t128798_ok : checkTreeNode 11 72 11 [1,5,0,3,0,0,4,8,7,2] [10] [] t128798 = true := by
  decide +kernel
def t128797 : CertTree := (.branch false t165387 [(2,t165388),(4,t165389)])
theorem t128797_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,4,10,7,2] [] [] t128797 = true := by
  dsimp only [t128797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165387_ok,t165388_ok,t165389_ok]
  decide +kernel
def t128796 : CertTree := (.branch false t165384 [(2,t165385),(7,t165386)])
theorem t128796_ok : checkTreeNode 11 72 11 [1,5,0,3,10,8,4,0,7,2] [] [] t128796 = true := by
  dsimp only [t128796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165384_ok,t165385_ok,t165386_ok]
  decide +kernel
def t128795 : CertTree := (.branch false t165381 [(4,t165382),(7,t165383)])
theorem t128795_ok : checkTreeNode 11 72 11 [1,5,10,3,0,8,4,0,7,2] [] [] t128795 = true := by
  dsimp only [t128795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165381_ok,t165382_ok,t165383_ok]
  decide +kernel
def t128794 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t128794_ok : checkTreeNode 11 72 11 [1,5,0,3,0,8,4,0,7,2] [10] [] t128794 = true := by
  decide +kernel
def t128793 : CertTree := (.advance 3 5 t165380)
theorem t128793_ok : checkTreeNode 11 72 11 [1,5,0,3,8,0,4,10,7,2] [] [] t128793 = true := by
  dsimp only [t128793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165380_ok]
  decide +kernel
def t128792 : CertTree := (.advance 3 5 t165379)
theorem t128792_ok : checkTreeNode 11 72 11 [1,5,0,3,8,10,4,0,7,2] [] [] t128792 = true := by
  dsimp only [t128792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165379_ok]
  decide +kernel
def t128791 : CertTree := (.advance 3 5 t165378)
theorem t128791_ok : checkTreeNode 11 72 11 [1,5,10,3,8,0,4,0,7,2] [] [] t128791 = true := by
  dsimp only [t128791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165378_ok]
  decide +kernel
def t128790 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t128790_ok : checkTreeNode 11 72 11 [1,5,0,3,8,0,4,0,7,2] [10] [] t128790 = true := by
  decide +kernel
def t128789 : CertTree := (.advance 6 8 t165377)
theorem t128789_ok : checkTreeNode 11 72 11 [1,5,0,3,0,9,4,7,8,2] [] [] t128789 = true := by
  dsimp only [t128789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165377_ok]
  decide +kernel
def t128788 : CertTree := (.advance 6 8 t165376)
theorem t128788_ok : checkTreeNode 11 72 11 [1,5,0,3,9,0,4,7,8,2] [] [] t128788 = true := by
  dsimp only [t128788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165376_ok]
  decide +kernel
def t128787 : CertTree := (.advance 5 7 t165375)
theorem t128787_ok : checkTreeNode 11 72 11 [1,5,0,3,0,7,4,9,8,2] [] [] t128787 = true := by
  dsimp only [t128787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165375_ok]
  decide +kernel
def t128786 : CertTree := (.advance 5 7 t165374)
theorem t128786_ok : checkTreeNode 11 72 11 [1,5,0,3,9,7,4,0,8,2] [] [] t128786 = true := by
  dsimp only [t128786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165374_ok]
  decide +kernel
def t128785 : CertTree := (.advance 5 7 t165373)
theorem t128785_ok : checkTreeNode 11 72 11 [1,5,9,3,0,7,4,0,8,2] [] [] t128785 = true := by
  dsimp only [t128785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165373_ok]
  decide +kernel
def t128784 : CertTree := (.advance 8 10 t165372)
theorem t128784_ok : checkTreeNode 11 72 11 [1,5,0,3,7,0,4,8,9,2] [] [] t128784 = true := by
  dsimp only [t128784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165372_ok]
  decide +kernel
def t128783 : CertTree := (.branch false t165369 [(2,t165370),(8,t165371)])
theorem t128783_ok : checkTreeNode 11 72 11 [1,5,0,3,7,9,4,8,0,2] [] [] t128783 = true := by
  dsimp only [t128783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165369_ok,t165370_ok,t165371_ok]
  decide +kernel
def t128782 : CertTree := (.advance 8 10 t165368)
theorem t128782_ok : checkTreeNode 11 72 11 [1,5,0,3,7,8,4,0,9,2] [] [] t128782 = true := by
  dsimp only [t128782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165368_ok]
  decide +kernel
def t128781 : CertTree := (.branch false t165365 [(2,t165366),(8,t165367)])
theorem t128781_ok : checkTreeNode 11 72 11 [1,5,0,3,7,8,4,9,0,2] [] [] t128781 = true := by
  dsimp only [t128781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165365_ok,t165366_ok,t165367_ok]
  decide +kernel
def t128780 : CertTree := (.advance 7 9 t165364)
theorem t128780_ok : checkTreeNode 11 72 11 [1,9,0,3,0,4,8,6,5,2] [] [] t128780 = true := by
  dsimp only [t128780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165364_ok]
  decide +kernel
def t128779 : CertTree := (.advance 7 9 t165363)
theorem t128779_ok : checkTreeNode 11 72 11 [1,8,0,3,0,4,10,6,5,2] [] [] t128779 = true := by
  dsimp only [t128779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165363_ok]
  decide +kernel
def t128778 : CertTree := (.conflictDup 3 5 7 10)
theorem t128778_ok : checkTreeNode 11 72 11 [1,8,0,3,10,4,0,6,5,2] [] [] t128778 = true := by
  decide +kernel
def t128777 : CertTree := (.conflictDup 2 4 7 10)
theorem t128777_ok : checkTreeNode 11 72 11 [1,8,10,3,0,4,0,6,5,2] [] [] t128777 = true := by
  decide +kernel
def t128776 : CertTree := (.advance 7 9 t165362)
theorem t128776_ok : checkTreeNode 11 72 11 [1,8,0,3,0,4,0,6,5,2] [10] [] t128776 = true := by
  dsimp only [t128776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165362_ok]
  decide +kernel
def t128775 : CertTree := (.advance 2 4 t165361)
theorem t128775_ok : checkTreeNode 11 72 11 [1,0,8,3,0,4,6,9,5,2] [] [] t128775 = true := by
  dsimp only [t128775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165361_ok]
  decide +kernel
def t128774 : CertTree := (.advance 2 4 t165360)
theorem t128774_ok : checkTreeNode 11 72 11 [1,0,8,3,9,4,6,0,5,2] [] [] t128774 = true := by
  dsimp only [t128774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165360_ok]
  decide +kernel
def t128773 : CertTree := (.branch false t165356 [(2,t165357),(4,t165358),(7,t165359)])
theorem t128773_ok : checkTreeNode 11 72 11 [1,8,0,3,0,4,6,0,5,2] [] [] t128773 = true := by
  dsimp only [t128773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165356_ok,t165357_ok,t165358_ok,t165359_ok]
  decide +kernel
def t128772 : CertTree := (.branch false t165352 [(1,t165353),(2,t165354),(7,t165355)])
theorem t128772_ok : checkTreeNode 11 72 11 [1,0,0,3,6,4,8,0,5,2] [] [] t128772 = true := by
  dsimp only [t128772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165352_ok,t165353_ok,t165354_ok,t165355_ok]
  decide +kernel
def t128771 : CertTree := (.advance 2 4 t165351)
theorem t128771_ok : checkTreeNode 11 72 11 [1,0,8,3,6,4,0,0,5,2] [] [] t128771 = true := by
  dsimp only [t128771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165351_ok]
  decide +kernel
def t128770 : CertTree := (.branch false t165348 [(1,t165349),(4,t165350)])
theorem t128770_ok : checkTreeNode 11 72 11 [1,0,6,3,0,4,10,8,5,2] [] [] t128770 = true := by
  dsimp only [t128770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165348_ok,t165349_ok,t165350_ok]
  decide +kernel
def t128769 : CertTree := (.conflictDup 3 5 7 9)
theorem t128769_ok : checkTreeNode 11 72 11 [1,0,6,3,10,4,0,8,5,2] [] [] t128769 = true := by
  decide +kernel
def t128768 : CertTree := (.advance 0 2 t165347)
theorem t128768_ok : checkTreeNode 11 72 11 [1,10,6,3,0,4,0,8,5,2] [] [] t128768 = true := by
  dsimp only [t128768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165347_ok]
  decide +kernel
def t128767 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t128767_ok : checkTreeNode 11 72 11 [1,0,6,3,0,4,0,8,5,2] [10] [] t128767 = true := by
  decide +kernel
def t128766 : CertTree := (.branch false t165344 [(1,t165345),(4,t165346)])
theorem t128766_ok : checkTreeNode 11 72 11 [1,0,6,3,0,4,8,10,5,2] [] [] t128766 = true := by
  dsimp only [t128766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165344_ok,t165345_ok,t165346_ok]
  decide +kernel
def t128765 : CertTree := (.branch false t165341 [(1,t165342),(7,t165343)])
theorem t128765_ok : checkTreeNode 11 72 11 [1,0,6,3,10,4,8,0,5,2] [] [] t128765 = true := by
  dsimp only [t128765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165341_ok,t165342_ok,t165343_ok]
  decide +kernel
def t128764 : CertTree := (.advance 0 2 t165340)
theorem t128764_ok : checkTreeNode 11 72 11 [1,10,6,3,0,4,8,0,5,2] [] [] t128764 = true := by
  dsimp only [t128764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165340_ok]
  decide +kernel
def t128763 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128763_ok : checkTreeNode 11 72 11 [1,0,6,3,0,4,8,0,5,2] [10] [] t128763 = true := by
  decide +kernel
def t128762 : CertTree := (.conflictDup 2 5 7 10)
theorem t128762_ok : checkTreeNode 11 72 11 [1,0,6,3,8,4,0,10,5,2] [] [] t128762 = true := by
  decide +kernel
def t128761 : CertTree := (.advance 3 5 t165339)
theorem t128761_ok : checkTreeNode 11 72 11 [1,0,6,3,8,4,10,0,5,2] [] [] t128761 = true := by
  dsimp only [t128761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165339_ok]
  decide +kernel
def t128760 : CertTree := (.conflictDup 0 2 3 5)
theorem t128760_ok : checkTreeNode 11 72 11 [1,10,6,3,8,4,0,0,5,2] [] [] t128760 = true := by
  decide +kernel
def t128759 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t128759_ok : checkTreeNode 11 72 11 [1,0,6,3,8,4,0,0,5,2] [10] [] t128759 = true := by
  decide +kernel
def t89324 : CertTree := (.advance 6 8 t128807)
theorem t89324_ok : checkTreeNode 11 72 10 [1,0,5,3,0,0,4,6,7,2] [] [] t89324 = true := by
  dsimp only [t89324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128807_ok]
  decide +kernel
def t89323 : CertTree := (.conflictDup 5 7 8 10)
theorem t89323_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,4,6,9,2] [] [] t89323 = true := by
  decide +kernel
def t89322 : CertTree := (.conflictDup 2 5 5 8)
theorem t89322_ok : checkTreeNode 11 72 10 [1,0,5,3,9,7,4,6,0,2] [] [] t89322 = true := by
  decide +kernel
def t89321 : CertTree := (.conflictDup 0 2 6 8)
theorem t89321_ok : checkTreeNode 11 72 10 [1,9,5,3,0,7,4,6,0,2] [] [] t89321 = true := by
  decide +kernel
def t89320 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89320_ok : checkTreeNode 11 72 10 [1,0,5,3,0,7,4,6,0,2] [9] [] t89320 = true := by
  decide +kernel
def t89319 : CertTree := (.advance 5 7 t128806)
theorem t89319_ok : checkTreeNode 11 72 10 [1,0,5,3,0,6,4,0,7,2] [] [] t89319 = true := by
  dsimp only [t89319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128806_ok]
  decide +kernel
def t89318 : CertTree := (.conflictDup 6 8 8 10)
theorem t89318_ok : checkTreeNode 11 72 10 [1,0,5,3,0,6,4,7,9,2] [] [] t89318 = true := by
  decide +kernel
def t89317 : CertTree := (.conflictDup 2 5 5 8)
theorem t89317_ok : checkTreeNode 11 72 10 [1,0,5,3,9,6,4,7,0,2] [] [] t89317 = true := by
  decide +kernel
def t89316 : CertTree := (.conflictDup 1 4 5 8)
theorem t89316_ok : checkTreeNode 11 72 10 [1,9,5,3,0,6,4,7,0,2] [] [] t89316 = true := by
  decide +kernel
def t89315 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t89315_ok : checkTreeNode 11 72 10 [1,0,5,3,0,6,4,7,0,2] [9] [] t89315 = true := by
  decide +kernel
def t89314 : CertTree := (.branch false t128802 [(1,t128803),(5,t128804),(8,t128805)])
theorem t89314_ok : checkTreeNode 11 72 10 [1,0,5,3,6,0,4,7,0,2] [] [] t89314 = true := by
  dsimp only [t89314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128802_ok,t128803_ok,t128804_ok,t128805_ok]
  decide +kernel
def t89313 : CertTree := (.branch false t128798 [(2,t128799),(4,t128800),(5,t128801)])
theorem t89313_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,4,8,7,2] [] [] t89313 = true := by
  dsimp only [t89313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128798_ok,t128799_ok,t128800_ok,t128801_ok]
  decide +kernel
def t89312 : CertTree := (.branch false t128794 [(2,t128795),(4,t128796),(7,t128797)])
theorem t89312_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,4,0,7,2] [] [] t89312 = true := by
  dsimp only [t89312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128794_ok,t128795_ok,t128796_ok,t128797_ok]
  decide +kernel
def t89311 : CertTree := (.branch false t128790 [(2,t128791),(5,t128792),(7,t128793)])
theorem t89311_ok : checkTreeNode 11 72 10 [1,5,0,3,8,0,4,0,7,2] [] [] t89311 = true := by
  dsimp only [t89311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128790_ok,t128791_ok,t128792_ok,t128793_ok]
  decide +kernel
def t89310 : CertTree := (.advance 8 10 t128789)
theorem t89310_ok : checkTreeNode 11 72 10 [1,5,0,3,0,9,4,7,8,2] [] [] t89310 = true := by
  dsimp only [t89310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128789_ok]
  decide +kernel
def t89309 : CertTree := (.advance 8 10 t128788)
theorem t89309_ok : checkTreeNode 11 72 10 [1,5,0,3,9,0,4,7,8,2] [] [] t89309 = true := by
  dsimp only [t89309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128788_ok]
  decide +kernel
def t89308 : CertTree := (.conflictDup 1 4 7 10)
theorem t89308_ok : checkTreeNode 11 72 10 [1,5,9,3,0,0,4,7,8,2] [] [] t89308 = true := by
  decide +kernel
def t89307 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t89307_ok : checkTreeNode 11 72 10 [1,5,0,3,0,0,4,7,8,2] [9] [] t89307 = true := by
  decide +kernel
def t89306 : CertTree := (.conflictDup 6 8 8 10)
theorem t89306_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,4,7,9,2] [] [] t89306 = true := by
  decide +kernel
def t89305 : CertTree := (.conflictDup 3 5 5 7)
theorem t89305_ok : checkTreeNode 11 72 10 [1,5,0,3,9,8,4,7,0,2] [] [] t89305 = true := by
  decide +kernel
def t89304 : CertTree := (.conflictDup 2 4 5 7)
theorem t89304_ok : checkTreeNode 11 72 10 [1,5,9,3,0,8,4,7,0,2] [] [] t89304 = true := by
  decide +kernel
def t89303 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t89303_ok : checkTreeNode 11 72 10 [1,5,0,3,0,8,4,7,0,2] [9] [] t89303 = true := by
  decide +kernel
def t89302 : CertTree := (.advance 8 10 t128787)
theorem t89302_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,4,9,8,2] [] [] t89302 = true := by
  dsimp only [t89302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128787_ok]
  decide +kernel
def t89301 : CertTree := (.advance 8 10 t128786)
theorem t89301_ok : checkTreeNode 11 72 10 [1,5,0,3,9,7,4,0,8,2] [] [] t89301 = true := by
  dsimp only [t89301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128786_ok]
  decide +kernel
def t89300 : CertTree := (.advance 8 10 t128785)
theorem t89300_ok : checkTreeNode 11 72 10 [1,5,9,3,0,7,4,0,8,2] [] [] t89300 = true := by
  dsimp only [t89300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128785_ok]
  decide +kernel
def t89299 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t89299_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,4,0,8,2] [9] [] t89299 = true := by
  decide +kernel
def t89298 : CertTree := (.conflictDup 5 7 8 10)
theorem t89298_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,4,8,9,2] [] [] t89298 = true := by
  decide +kernel
def t89297 : CertTree := (.conflictDup 3 5 6 8)
theorem t89297_ok : checkTreeNode 11 72 10 [1,5,0,3,9,7,4,8,0,2] [] [] t89297 = true := by
  decide +kernel
def t89296 : CertTree := (.conflictDup 2 4 6 8)
theorem t89296_ok : checkTreeNode 11 72 10 [1,5,9,3,0,7,4,8,0,2] [] [] t89296 = true := by
  decide +kernel
def t89295 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t89295_ok : checkTreeNode 11 72 10 [1,5,0,3,0,7,4,8,0,2] [9] [] t89295 = true := by
  decide +kernel
def t89294 : CertTree := (.advance 3 5 t128784)
theorem t89294_ok : checkTreeNode 11 72 10 [1,5,0,3,7,0,4,8,9,2] [] [] t89294 = true := by
  dsimp only [t89294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128784_ok]
  decide +kernel
def t89293 : CertTree := (.advance 3 5 t128783)
theorem t89293_ok : checkTreeNode 11 72 10 [1,5,0,3,7,9,4,8,0,2] [] [] t89293 = true := by
  dsimp only [t89293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128783_ok]
  decide +kernel
def t89292 : CertTree := (.conflictDup 2 4 6 8)
theorem t89292_ok : checkTreeNode 11 72 10 [1,5,9,3,7,0,4,8,0,2] [] [] t89292 = true := by
  decide +kernel
def t89291 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t89291_ok : checkTreeNode 11 72 10 [1,5,0,3,7,0,4,8,0,2] [9] [] t89291 = true := by
  decide +kernel
def t89290 : CertTree := (.advance 3 5 t128782)
theorem t89290_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,4,0,9,2] [] [] t89290 = true := by
  dsimp only [t89290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128782_ok]
  decide +kernel
def t89289 : CertTree := (.advance 3 5 t128781)
theorem t89289_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,4,9,0,2] [] [] t89289 = true := by
  dsimp only [t89289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128781_ok]
  decide +kernel
def t89288 : CertTree := (.conflictDup 2 4 5 7)
theorem t89288_ok : checkTreeNode 11 72 10 [1,5,9,3,7,8,4,0,0,2] [] [] t89288 = true := by
  decide +kernel
def t89287 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t89287_ok : checkTreeNode 11 72 10 [1,5,0,3,7,8,4,0,0,2] [9] [] t89287 = true := by
  decide +kernel
def t89286 : CertTree := (.conflictDup 4 6 7 10)
theorem t89286_ok : checkTreeNode 11 72 10 [1,0,0,3,9,4,8,6,5,2] [] [] t89286 = true := by
  decide +kernel
def t89285 : CertTree := (.conflictDup 2 4 5 7)
theorem t89285_ok : checkTreeNode 11 72 10 [1,0,9,3,0,4,8,6,5,2] [] [] t89285 = true := by
  decide +kernel
def t89284 : CertTree := (.advance 0 2 t128780)
theorem t89284_ok : checkTreeNode 11 72 10 [1,9,0,3,0,4,8,6,5,2] [] [] t89284 = true := by
  dsimp only [t89284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128780_ok]
  decide +kernel
def t89283 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t89283_ok : checkTreeNode 11 72 10 [1,0,0,3,0,4,8,6,5,2] [9] [] t89283 = true := by
  decide +kernel
def t89282 : CertTree := (.branch false t128776 [(2,t128777),(4,t128778),(6,t128779)])
theorem t89282_ok : checkTreeNode 11 72 10 [1,8,0,3,0,4,0,6,5,2] [] [] t89282 = true := by
  dsimp only [t89282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128776_ok,t128777_ok,t128778_ok,t128779_ok]
  decide +kernel
def t89281 : CertTree := (.conflictDup 3 6 6 8)
theorem t89281_ok : checkTreeNode 11 72 10 [1,0,0,3,8,4,6,9,5,2] [] [] t89281 = true := by
  decide +kernel
def t89280 : CertTree := (.conflictDup 2 4 4 6)
theorem t89280_ok : checkTreeNode 11 72 10 [1,0,9,3,8,4,6,0,5,2] [] [] t89280 = true := by
  decide +kernel
def t89279 : CertTree := (.conflictDup 0 2 5 7)
theorem t89279_ok : checkTreeNode 11 72 10 [1,9,0,3,8,4,6,0,5,2] [] [] t89279 = true := by
  decide +kernel
def t89278 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t89278_ok : checkTreeNode 11 72 10 [1,0,0,3,8,4,6,0,5,2] [9] [] t89278 = true := by
  decide +kernel
def t89277 : CertTree := (.advance 5 7 t128775)
theorem t89277_ok : checkTreeNode 11 72 10 [1,0,8,3,0,4,6,9,5,2] [] [] t89277 = true := by
  dsimp only [t89277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128775_ok]
  decide +kernel
def t89276 : CertTree := (.advance 5 7 t128774)
theorem t89276_ok : checkTreeNode 11 72 10 [1,0,8,3,9,4,6,0,5,2] [] [] t89276 = true := by
  dsimp only [t89276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128774_ok]
  decide +kernel
def t89275 : CertTree := (.conflictDup 0 2 5 7)
theorem t89275_ok : checkTreeNode 11 72 10 [1,9,8,3,0,4,6,0,5,2] [] [] t89275 = true := by
  decide +kernel
def t89274 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t89274_ok : checkTreeNode 11 72 10 [1,0,8,3,0,4,6,0,5,2] [9] [] t89274 = true := by
  decide +kernel
def t89273 : CertTree := (.advance 5 7 t128773)
theorem t89273_ok : checkTreeNode 11 72 10 [1,8,0,3,0,4,6,0,5,2] [] [] t89273 = true := by
  dsimp only [t89273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128773_ok]
  decide +kernel
def t89272 : CertTree := (.advance 4 6 t128772)
theorem t89272_ok : checkTreeNode 11 72 10 [1,0,0,3,6,4,8,0,5,2] [] [] t89272 = true := by
  dsimp only [t89272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128772_ok]
  decide +kernel
def t89271 : CertTree := (.advance 4 6 t128771)
theorem t89271_ok : checkTreeNode 11 72 10 [1,0,8,3,6,4,0,0,5,2] [] [] t89271 = true := by
  dsimp only [t89271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128771_ok]
  decide +kernel
def t89270 : CertTree := (.branch false t128767 [(1,t128768),(4,t128769),(6,t128770)])
theorem t89270_ok : checkTreeNode 11 72 10 [1,0,6,3,0,4,0,8,5,2] [] [] t89270 = true := by
  dsimp only [t89270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128767_ok,t128768_ok,t128769_ok,t128770_ok]
  decide +kernel
def t89269 : CertTree := (.branch false t128763 [(1,t128764),(4,t128765),(7,t128766)])
theorem t89269_ok : checkTreeNode 11 72 10 [1,0,6,3,0,4,8,0,5,2] [] [] t89269 = true := by
  dsimp only [t89269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128763_ok,t128764_ok,t128765_ok,t128766_ok]
  decide +kernel
def t89268 : CertTree := (.branch false t128759 [(1,t128760),(6,t128761),(7,t128762)])
theorem t89268_ok : checkTreeNode 11 72 10 [1,0,6,3,8,4,0,0,5,2] [] [] t89268 = true := by
  dsimp only [t89268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128759_ok,t128760_ok,t128761_ok,t128762_ok]
  decide +kernel
def t53687 : CertTree := (.advance 8 10 t89324)
theorem t53687_ok : checkTreeNode 11 72 9 [1,0,5,3,0,0,4,6,7,2] [] [] t53687 = true := by
  dsimp only [t53687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89324_ok]
  decide +kernel
def t53686 : CertTree := (.branch false t89320 [(1,t89321),(4,t89322),(8,t89323)])
theorem t53686_ok : checkTreeNode 11 72 9 [1,0,5,3,0,7,4,6,0,2] [] [] t53686 = true := by
  dsimp only [t53686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89320_ok,t89321_ok,t89322_ok,t89323_ok]
  decide +kernel
def t53685 : CertTree := (.advance 8 10 t89319)
theorem t53685_ok : checkTreeNode 11 72 9 [1,0,5,3,0,6,4,0,7,2] [] [] t53685 = true := by
  dsimp only [t53685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89319_ok]
  decide +kernel
def t53684 : CertTree := (.branch false t89315 [(1,t89316),(4,t89317),(8,t89318)])
theorem t53684_ok : checkTreeNode 11 72 9 [1,0,5,3,0,6,4,7,0,2] [] [] t53684 = true := by
  dsimp only [t53684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89315_ok,t89316_ok,t89317_ok,t89318_ok]
  decide +kernel
def t53683 : CertTree := (.advance 3 5 t89314)
theorem t53683_ok : checkTreeNode 11 72 9 [1,0,5,3,6,0,4,7,0,2] [] [] t53683 = true := by
  dsimp only [t53683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89314_ok]
  decide +kernel
def t53682 : CertTree := (.advance 8 10 t89313)
theorem t53682_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,4,8,7,2] [] [] t53682 = true := by
  dsimp only [t53682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89313_ok]
  decide +kernel
def t53681 : CertTree := (.advance 8 10 t89312)
theorem t53681_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,4,0,7,2] [] [] t53681 = true := by
  dsimp only [t53681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89312_ok]
  decide +kernel
def t53680 : CertTree := (.advance 8 10 t89311)
theorem t53680_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,4,0,7,2] [] [] t53680 = true := by
  dsimp only [t53680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89311_ok]
  decide +kernel
def t53679 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t53679_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,4,0,7,2] [] [] t53679 = true := by
  decide +kernel
def t53678 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t53678_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,4,0,7,2] [8] [] t53678 = true := by
  decide +kernel
def t53677 : CertTree := (.branch false t89307 [(2,t89308),(4,t89309),(5,t89310)])
theorem t53677_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,4,7,8,2] [] [] t53677 = true := by
  dsimp only [t53677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89307_ok,t89308_ok,t89309_ok,t89310_ok]
  decide +kernel
def t53676 : CertTree := (.branch false t89303 [(2,t89304),(4,t89305),(8,t89306)])
theorem t53676_ok : checkTreeNode 11 72 9 [1,5,0,3,0,8,4,7,0,2] [] [] t53676 = true := by
  dsimp only [t53676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89303_ok,t89304_ok,t89305_ok,t89306_ok]
  decide +kernel
def t53675 : CertTree := (.conflictDup 3 5 6 8)
theorem t53675_ok : checkTreeNode 11 72 9 [1,5,0,3,8,0,4,7,0,2] [] [] t53675 = true := by
  decide +kernel
def t53674 : CertTree := (.conflictDup 2 4 6 8)
theorem t53674_ok : checkTreeNode 11 72 9 [1,5,8,3,0,0,4,7,0,2] [] [] t53674 = true := by
  decide +kernel
def t53673 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t53673_ok : checkTreeNode 11 72 9 [1,5,0,3,0,0,4,7,0,2] [8] [] t53673 = true := by
  decide +kernel
def t53672 : CertTree := (.branch false t89299 [(2,t89300),(4,t89301),(7,t89302)])
theorem t53672_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,4,0,8,2] [] [] t53672 = true := by
  dsimp only [t53672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89299_ok,t89300_ok,t89301_ok,t89302_ok]
  decide +kernel
def t53671 : CertTree := (.branch false t89295 [(2,t89296),(4,t89297),(8,t89298)])
theorem t53671_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,4,8,0,2] [] [] t53671 = true := by
  dsimp only [t53671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89295_ok,t89296_ok,t89297_ok,t89298_ok]
  decide +kernel
def t53670 : CertTree := (.conflictDup 3 5 5 7)
theorem t53670_ok : checkTreeNode 11 72 9 [1,5,0,3,8,7,4,0,0,2] [] [] t53670 = true := by
  decide +kernel
def t53669 : CertTree := (.conflictDup 2 4 5 7)
theorem t53669_ok : checkTreeNode 11 72 9 [1,5,8,3,0,7,4,0,0,2] [] [] t53669 = true := by
  decide +kernel
def t53668 : CertTree := (.dual 7 [(1,p 0xaaa520e21061e39482c418820c2)] [])
theorem t53668_ok : checkTreeNode 11 72 9 [1,5,0,3,0,7,4,0,0,2] [8] [] t53668 = true := by
  decide +kernel
def t53667 : CertTree := (.conflictDup 3 5 8 10)
theorem t53667_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,4,0,8,2] [] [] t53667 = true := by
  decide +kernel
def t53666 : CertTree := (.branch false t89291 [(2,t89292),(5,t89293),(8,t89294)])
theorem t53666_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,4,8,0,2] [] [] t53666 = true := by
  dsimp only [t53666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89291_ok,t89292_ok,t89293_ok,t89294_ok]
  decide +kernel
def t53665 : CertTree := (.branch false t89287 [(2,t89288),(7,t89289),(8,t89290)])
theorem t53665_ok : checkTreeNode 11 72 9 [1,5,0,3,7,8,4,0,0,2] [] [] t53665 = true := by
  dsimp only [t53665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89287_ok,t89288_ok,t89289_ok,t89290_ok]
  decide +kernel
def t53664 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t53664_ok : checkTreeNode 11 72 9 [1,5,8,3,7,0,4,0,0,2] [] [] t53664 = true := by
  decide +kernel
def t53663 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t53663_ok : checkTreeNode 11 72 9 [1,5,0,3,7,0,4,0,0,2] [8] [] t53663 = true := by
  decide +kernel
def t53662 : CertTree := (.branch false t89283 [(1,t89284),(2,t89285),(4,t89286)])
theorem t53662_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,8,6,5,2] [] [] t53662 = true := by
  dsimp only [t53662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89283_ok,t89284_ok,t89285_ok,t89286_ok]
  decide +kernel
def t53661 : CertTree := (.conflictDup 3 5 7 9)
theorem t53661_ok : checkTreeNode 11 72 9 [1,0,0,3,8,4,0,6,5,2] [] [] t53661 = true := by
  decide +kernel
def t53660 : CertTree := (.conflictDup 2 4 7 9)
theorem t53660_ok : checkTreeNode 11 72 9 [1,0,8,3,0,4,0,6,5,2] [] [] t53660 = true := by
  decide +kernel
def t53659 : CertTree := (.advance 0 2 t89282)
theorem t53659_ok : checkTreeNode 11 72 9 [1,8,0,3,0,4,0,6,5,2] [] [] t53659 = true := by
  dsimp only [t53659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89282_ok]
  decide +kernel
def t53658 : CertTree := (.dual 8 [(1,p 0x2a49cc3462904922082),(1,p 0x39ce34629048a1082)] [])
theorem t53658_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,0,6,5,2] [8] [] t53658 = true := by
  decide +kernel
def t53657 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t53657_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,6,8,5,2] [] [] t53657 = true := by
  decide +kernel
def t53656 : CertTree := (.branch false t89278 [(1,t89279),(2,t89280),(7,t89281)])
theorem t53656_ok : checkTreeNode 11 72 9 [1,0,0,3,8,4,6,0,5,2] [] [] t53656 = true := by
  dsimp only [t53656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89278_ok,t89279_ok,t89280_ok,t89281_ok]
  decide +kernel
def t53655 : CertTree := (.branch false t89274 [(1,t89275),(4,t89276),(7,t89277)])
theorem t53655_ok : checkTreeNode 11 72 9 [1,0,8,3,0,4,6,0,5,2] [] [] t53655 = true := by
  dsimp only [t53655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89274_ok,t89275_ok,t89276_ok,t89277_ok]
  decide +kernel
def t53654 : CertTree := (.advance 0 2 t89273)
theorem t53654_ok : checkTreeNode 11 72 9 [1,8,0,3,0,4,6,0,5,2] [] [] t53654 = true := by
  dsimp only [t53654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89273_ok]
  decide +kernel
def t53653 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t53653_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,6,0,5,2] [8] [] t53653 = true := by
  decide +kernel
def t53652 : CertTree := (.conflictDup 3 6 7 9)
theorem t53652_ok : checkTreeNode 11 72 9 [1,0,0,3,6,4,0,8,5,2] [] [] t53652 = true := by
  decide +kernel
def t53651 : CertTree := (.advance 3 5 t89272)
theorem t53651_ok : checkTreeNode 11 72 9 [1,0,0,3,6,4,8,0,5,2] [] [] t53651 = true := by
  dsimp only [t53651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89272_ok]
  decide +kernel
def t53650 : CertTree := (.advance 3 5 t89271)
theorem t53650_ok : checkTreeNode 11 72 9 [1,0,8,3,6,4,0,0,5,2] [] [] t53650 = true := by
  dsimp only [t53650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89271_ok]
  decide +kernel
def t53649 : CertTree := (.conflictDup 0 2 3 5)
theorem t53649_ok : checkTreeNode 11 72 9 [1,8,0,3,6,4,0,0,5,2] [] [] t53649 = true := by
  decide +kernel
def t53648 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t53648_ok : checkTreeNode 11 72 9 [1,0,0,3,6,4,0,0,5,2] [8] [] t53648 = true := by
  decide +kernel
def t53647 : CertTree := (.advance 2 4 t89270)
theorem t53647_ok : checkTreeNode 11 72 9 [1,0,6,3,0,4,0,8,5,2] [] [] t53647 = true := by
  dsimp only [t53647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89270_ok]
  decide +kernel
def t53646 : CertTree := (.advance 2 4 t89269)
theorem t53646_ok : checkTreeNode 11 72 9 [1,0,6,3,0,4,8,0,5,2] [] [] t53646 = true := by
  dsimp only [t53646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89269_ok]
  decide +kernel
def t53645 : CertTree := (.advance 2 4 t89268)
theorem t53645_ok : checkTreeNode 11 72 9 [1,0,6,3,8,4,0,0,5,2] [] [] t53645 = true := by
  dsimp only [t53645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89268_ok]
  decide +kernel
def t53644 : CertTree := (.conflictDup 0 2 2 4)
theorem t53644_ok : checkTreeNode 11 72 9 [1,8,6,3,0,4,0,0,5,2] [] [] t53644 = true := by
  decide +kernel
def t53643 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53643_ok : checkTreeNode 11 72 9 [1,0,6,3,0,4,0,0,5,2] [8] [] t53643 = true := by
  decide +kernel
def t27528 : CertTree := (.advance 2 4 t53687)
theorem t27528_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,4,6,7,2] [] [] t27528 = true := by
  dsimp only [t27528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53687_ok]
  decide +kernel
def t27527 : CertTree := (.advance 2 4 t53686)
theorem t27527_ok : checkTreeNode 11 72 8 [1,0,5,3,0,7,4,6,0,2] [] [] t27527 = true := by
  dsimp only [t27527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53686_ok]
  decide +kernel
def t27526 : CertTree := (.conflictDup 3 5 6 8)
theorem t27526_ok : checkTreeNode 11 72 8 [1,0,5,3,7,0,4,6,0,2] [] [] t27526 = true := by
  decide +kernel
def t27525 : CertTree := (.conflictDup 0 2 2 4)
theorem t27525_ok : checkTreeNode 11 72 8 [1,7,5,3,0,0,4,6,0,2] [] [] t27525 = true := by
  decide +kernel
def t27524 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t27524_ok : checkTreeNode 11 72 8 [1,0,5,3,0,0,4,6,0,2] [7] [] t27524 = true := by
  decide +kernel
def t27523 : CertTree := (.advance 2 4 t53685)
theorem t27523_ok : checkTreeNode 11 72 8 [1,0,5,3,0,6,4,0,7,2] [] [] t27523 = true := by
  dsimp only [t27523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53685_ok]
  decide +kernel
def t27522 : CertTree := (.advance 2 4 t53684)
theorem t27522_ok : checkTreeNode 11 72 8 [1,0,5,3,0,6,4,7,0,2] [] [] t27522 = true := by
  dsimp only [t27522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53684_ok]
  decide +kernel
def t27521 : CertTree := (.conflictDup 3 5 5 7)
theorem t27521_ok : checkTreeNode 11 72 8 [1,0,5,3,7,6,4,0,0,2] [] [] t27521 = true := by
  decide +kernel
def t27520 : CertTree := (.conflictDup 0 2 2 4)
theorem t27520_ok : checkTreeNode 11 72 8 [1,7,5,3,0,6,4,0,0,2] [] [] t27520 = true := by
  decide +kernel
def t27519 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t27519_ok : checkTreeNode 11 72 8 [1,0,5,3,0,6,4,0,0,2] [7] [] t27519 = true := by
  decide +kernel
def t27518 : CertTree := (.conflictDup 3 5 8 10)
theorem t27518_ok : checkTreeNode 11 72 8 [1,0,5,3,6,0,4,0,7,2] [] [] t27518 = true := by
  decide +kernel
def t27517 : CertTree := (.advance 2 4 t53683)
theorem t27517_ok : checkTreeNode 11 72 8 [1,0,5,3,6,0,4,7,0,2] [] [] t27517 = true := by
  dsimp only [t27517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53683_ok]
  decide +kernel
def t27516 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t27516_ok : checkTreeNode 11 72 8 [1,0,5,3,6,7,4,0,0,2] [] [] t27516 = true := by
  decide +kernel
def t27515 : CertTree := (.conflictDup 0 2 2 4)
theorem t27515_ok : checkTreeNode 11 72 8 [1,7,5,3,6,0,4,0,0,2] [] [] t27515 = true := by
  decide +kernel
def t27514 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t27514_ok : checkTreeNode 11 72 8 [1,0,5,3,6,0,4,0,0,2] [7] [] t27514 = true := by
  decide +kernel
def t27513 : CertTree := (.branch false t53678 [(2,t53679),(4,t53680),(5,t53681),(7,t53682)])
theorem t27513_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,4,0,7,2] [] [] t27513 = true := by
  dsimp only [t27513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53678_ok,t53679_ok,t53680_ok,t53681_ok,t53682_ok]
  decide +kernel
def t27512 : CertTree := (.branch false t53673 [(2,t53674),(4,t53675),(5,t53676),(8,t53677)])
theorem t27512_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,4,7,0,2] [] [] t27512 = true := by
  dsimp only [t27512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53673_ok,t53674_ok,t53675_ok,t53676_ok,t53677_ok]
  decide +kernel
def t27511 : CertTree := (.branch false t53668 [(2,t53669),(4,t53670),(7,t53671),(8,t53672)])
theorem t27511_ok : checkTreeNode 11 72 8 [1,5,0,3,0,7,4,0,0,2] [] [] t27511 = true := by
  dsimp only [t27511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53668_ok,t53669_ok,t53670_ok,t53671_ok,t53672_ok]
  decide +kernel
def t27510 : CertTree := (.branch false t53663 [(2,t53664),(5,t53665),(7,t53666),(8,t53667)])
theorem t27510_ok : checkTreeNode 11 72 8 [1,5,0,3,7,0,4,0,0,2] [] [] t27510 = true := by
  dsimp only [t27510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53663_ok,t53664_ok,t53665_ok,t53666_ok,t53667_ok]
  decide +kernel
def t27509 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t27509_ok : checkTreeNode 11 72 8 [1,5,7,3,0,0,4,0,0,2] [] [] t27509 = true := by
  decide +kernel
def t27508 : CertTree := (.dual 10003 [(714,p 0x1554a41c89e39482c418820c2),(715,p 0x1554a41c89e31482c418820c2),(714,p 0x29291a294a)] [])
theorem t27508_ok : checkTreeNode 11 72 8 [1,5,0,3,0,0,4,0,0,2] [7] [] t27508 = true := by
  decide +kernel
def t27507 : CertTree := (.branch false t53658 [(1,t53659),(2,t53660),(4,t53661),(6,t53662)])
theorem t27507_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,0,6,5,2] [] [] t27507 = true := by
  dsimp only [t27507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53658_ok,t53659_ok,t53660_ok,t53661_ok,t53662_ok]
  decide +kernel
def t27506 : CertTree := (.branch false t53653 [(1,t53654),(2,t53655),(4,t53656),(7,t53657)])
theorem t27506_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,6,0,5,2] [] [] t27506 = true := by
  dsimp only [t27506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53653_ok,t53654_ok,t53655_ok,t53656_ok,t53657_ok]
  decide +kernel
def t27505 : CertTree := (.branch false t53648 [(1,t53649),(2,t53650),(6,t53651),(7,t53652)])
theorem t27505_ok : checkTreeNode 11 72 8 [1,0,0,3,6,4,0,0,5,2] [] [] t27505 = true := by
  dsimp only [t27505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53648_ok,t53649_ok,t53650_ok,t53651_ok,t53652_ok]
  decide +kernel
def t27504 : CertTree := (.branch false t53643 [(1,t53644),(4,t53645),(6,t53646),(7,t53647)])
theorem t27504_ok : checkTreeNode 11 72 8 [1,0,6,3,0,4,0,0,5,2] [] [] t27504 = true := by
  dsimp only [t27504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53643_ok,t53644_ok,t53645_ok,t53646_ok,t53647_ok]
  decide +kernel
def t11361 : CertTree := (.conflictDup 2 4 8 10)
theorem t11361_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,4,0,6,2] [] [] t11361 = true := by
  decide +kernel
def t11360 : CertTree := (.branch false t27524 [(1,t27525),(4,t27526),(5,t27527),(8,t27528)])
theorem t11360_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,4,6,0,2] [] [] t11360 = true := by
  dsimp only [t11360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27524_ok,t27525_ok,t27526_ok,t27527_ok,t27528_ok]
  decide +kernel
def t11359 : CertTree := (.branch false t27519 [(1,t27520),(4,t27521),(7,t27522),(8,t27523)])
theorem t11359_ok : checkTreeNode 11 72 7 [1,0,5,3,0,6,4,0,0,2] [] [] t11359 = true := by
  dsimp only [t11359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27519_ok,t27520_ok,t27521_ok,t27522_ok,t27523_ok]
  decide +kernel
def t11358 : CertTree := (.branch false t27514 [(1,t27515),(5,t27516),(7,t27517),(8,t27518)])
theorem t11358_ok : checkTreeNode 11 72 7 [1,0,5,3,6,0,4,0,0,2] [] [] t11358 = true := by
  dsimp only [t11358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27514_ok,t27515_ok,t27516_ok,t27517_ok,t27518_ok]
  decide +kernel
def t11357 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t11357_ok : checkTreeNode 11 72 7 [1,6,5,3,0,0,4,0,0,2] [] [] t11357 = true := by
  decide +kernel
def t11356 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11356_ok : checkTreeNode 11 72 7 [1,0,5,3,0,0,4,0,0,2] [6] [] t11356 = true := by
  decide +kernel
def t11355 : CertTree := (.branch false t27508 [(2,t27509),(4,t27510),(5,t27511),(7,t27512),(8,t27513)])
theorem t11355_ok : checkTreeNode 11 72 7 [1,5,0,3,0,0,4,0,0,2] [] [] t11355 = true := by
  dsimp only [t11355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27508_ok,t27509_ok,t27510_ok,t27511_ok,t27512_ok,t27513_ok]
  decide +kernel
def t11354 : CertTree := (.advance 8 10 t27507)
theorem t11354_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,6,5,2] [] [] t11354 = true := by
  dsimp only [t11354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27507_ok]
  decide +kernel
def t11353 : CertTree := (.advance 8 10 t27506)
theorem t11353_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,6,0,5,2] [] [] t11353 = true := by
  dsimp only [t11353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27506_ok]
  decide +kernel
def t11352 : CertTree := (.advance 8 10 t27505)
theorem t11352_ok : checkTreeNode 11 72 7 [1,0,0,3,6,4,0,0,5,2] [] [] t11352 = true := by
  dsimp only [t11352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27505_ok]
  decide +kernel
def t11351 : CertTree := (.advance 8 10 t27504)
theorem t11351_ok : checkTreeNode 11 72 7 [1,0,6,3,0,4,0,0,5,2] [] [] t11351 = true := by
  dsimp only [t11351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27504_ok]
  decide +kernel
def t11350 : CertTree := (.conflictDup 0 2 8 10)
theorem t11350_ok : checkTreeNode 11 72 7 [1,6,0,3,0,4,0,0,5,2] [] [] t11350 = true := by
  decide +kernel
def t11349 : CertTree := (.dual 10002 [(625,p 0xaaa49cc3c72906922082),(417,p 0xaaa41cc3c62905922082),(208,p 0xaa239cc3462904922082),(417,p 0xa9e39cc34629048a1082),(833,p 0xa1082)] [])
theorem t11349_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,0,0,5,2] [6] [] t11349 = true := by
  decide +kernel
def t3605 : CertTree := (.branch false t11356 [(1,t11357),(4,t11358),(5,t11359),(7,t11360),(8,t11361)])
theorem t3605_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,4,0,0,2] [] [] t3605 = true := by
  dsimp only [t3605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11356_ok,t11357_ok,t11358_ok,t11359_ok,t11360_ok,t11361_ok]
  decide +kernel
def t3604 : CertTree := (.advance 0 2 t11355)
theorem t3604_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,4,0,0,2] [] [] t3604 = true := by
  dsimp only [t3604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11355_ok]
  decide +kernel
def t3603 : CertTree := (.dual 10002 [(1364,p 0x2aa9483913c62905922082),(454,p 0x2a42103c629438a1082),(455,p 0x14948d14a50a1082)] [])
theorem t3603_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,4,0,0,2] [5] [] t3603 = true := by
  decide +kernel
def t3602 : CertTree := (.branch false t11349 [(1,t11350),(2,t11351),(4,t11352),(6,t11353),(7,t11354)])
theorem t3602_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,0,0,5,2] [] [] t3602 = true := by
  dsimp only [t3602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11349_ok,t11350_ok,t11351_ok,t11352_ok,t11353_ok,t11354_ok]
  decide +kernel
end Pure11L72
