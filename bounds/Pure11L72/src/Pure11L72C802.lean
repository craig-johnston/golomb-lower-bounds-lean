import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227500 : CertTree := (.conflictDup 0 3 6 9)
theorem t227500_ok : checkTreeNode 11 72 16 [2,1,15,10,7,9,4,8,6,5] [] [] t227500 = true := by
  decide +kernel
def t227499 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227499_ok : checkTreeNode 11 72 16 [2,1,0,10,7,9,4,8,6,5] [15] [] t227499 = true := by
  decide +kernel
def t223921 : CertTree := (.branch false t227499 [(2,t227500)])
theorem t223921_ok : checkTreeNode 11 72 15 [2,1,0,10,7,9,4,8,6,5] [] [] t223921 = true := by
  dsimp only [t223921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227499_ok,t227500_ok]
  decide +kernel
def t223920 : CertTree := (.conflictDup 1 3 7 9)
theorem t223920_ok : checkTreeNode 11 72 15 [2,1,14,7,10,8,4,9,6,5] [] [] t223920 = true := by
  decide +kernel
def t223919 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223919_ok : checkTreeNode 11 72 15 [2,1,0,7,10,8,4,9,6,5] [14] [] t223919 = true := by
  decide +kernel
def t215453 : CertTree := (.advance 7 9 t223921)
theorem t215453_ok : checkTreeNode 11 72 14 [2,1,0,10,7,9,4,8,6,5] [] [] t215453 = true := by
  dsimp only [t215453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223921_ok]
  decide +kernel
def t215452 : CertTree := (.conflictDup 2 5 7 10)
theorem t215452_ok : checkTreeNode 11 72 14 [2,1,9,8,7,0,4,13,6,5] [] [] t215452 = true := by
  decide +kernel
def t215451 : CertTree := (.conflictDup 2 4 5 7)
theorem t215451_ok : checkTreeNode 11 72 14 [2,1,9,8,7,13,4,0,6,5] [] [] t215451 = true := by
  decide +kernel
def t215450 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t215450_ok : checkTreeNode 11 72 14 [2,1,9,8,7,0,4,0,6,5] [13] [] t215450 = true := by
  decide +kernel
def t215449 : CertTree := (.branch false t223919 [(2,t223920)])
theorem t215449_ok : checkTreeNode 11 72 14 [2,1,0,7,10,8,4,9,6,5] [] [] t215449 = true := by
  dsimp only [t215449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223919_ok,t223920_ok]
  decide +kernel
def t215448 : CertTree := (.conflictDup 2 5 7 10)
theorem t215448_ok : checkTreeNode 11 72 14 [2,1,9,7,8,0,4,13,6,5] [] [] t215448 = true := by
  decide +kernel
def t215447 : CertTree := (.conflictDup 1 4 5 7)
theorem t215447_ok : checkTreeNode 11 72 14 [2,1,9,7,8,13,4,0,6,5] [] [] t215447 = true := by
  decide +kernel
def t215446 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t215446_ok : checkTreeNode 11 72 14 [2,1,9,7,8,0,4,0,6,5] [13] [] t215446 = true := by
  decide +kernel
def t198103 : CertTree := (.advance 5 7 t215453)
theorem t198103_ok : checkTreeNode 11 72 13 [2,1,0,10,7,9,4,8,6,5] [] [] t198103 = true := by
  dsimp only [t198103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215453_ok]
  decide +kernel
def t198102 : CertTree := (.branch false t215450 [(5,t215451),(7,t215452)])
theorem t198102_ok : checkTreeNode 11 72 13 [2,1,9,8,7,0,4,0,6,5] [] [] t198102 = true := by
  dsimp only [t198102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215450_ok,t215451_ok,t215452_ok]
  decide +kernel
def t198101 : CertTree := (.advance 6 8 t215449)
theorem t198101_ok : checkTreeNode 11 72 13 [2,1,0,7,10,8,4,9,6,5] [] [] t198101 = true := by
  dsimp only [t198101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215449_ok]
  decide +kernel
def t198100 : CertTree := (.branch false t215446 [(5,t215447),(7,t215448)])
theorem t198100_ok : checkTreeNode 11 72 13 [2,1,9,7,8,0,4,0,6,5] [] [] t198100 = true := by
  dsimp only [t198100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215446_ok,t215447_ok,t215448_ok]
  decide +kernel
def t198099 : CertTree := (.conflictDup 3 5 7 10)
theorem t198099_ok : checkTreeNode 11 72 13 [2,1,0,8,12,7,4,6,9,5] [] [] t198099 = true := by
  decide +kernel
def t198098 : CertTree := (.conflictDup 2 4 7 10)
theorem t198098_ok : checkTreeNode 11 72 13 [2,1,12,8,0,7,4,6,9,5] [] [] t198098 = true := by
  decide +kernel
def t198097 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198097_ok : checkTreeNode 11 72 13 [2,1,0,8,0,7,4,6,9,5] [12] [] t198097 = true := by
  decide +kernel
def t198096 : CertTree := (.conflictDup 1 3 8 10)
theorem t198096_ok : checkTreeNode 11 72 13 [2,1,12,7,9,11,4,6,8,5] [] [] t198096 = true := by
  decide +kernel
def t198095 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198095_ok : checkTreeNode 11 72 13 [2,1,0,7,9,11,4,6,8,5] [12] [] t198095 = true := by
  decide +kernel
def t198094 : CertTree := (.conflictDup 3 5 6 9)
theorem t198094_ok : checkTreeNode 11 72 13 [2,1,0,8,12,6,4,7,9,5] [] [] t198094 = true := by
  decide +kernel
def t198093 : CertTree := (.conflictDup 1 4 7 10)
theorem t198093_ok : checkTreeNode 11 72 13 [2,1,12,8,0,6,4,7,9,5] [] [] t198093 = true := by
  decide +kernel
def t198092 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198092_ok : checkTreeNode 11 72 13 [2,1,0,8,0,6,4,7,9,5] [12] [] t198092 = true := by
  decide +kernel
def t170296 : CertTree := (.advance 6 8 t198103)
theorem t170296_ok : checkTreeNode 11 72 12 [2,1,0,10,7,9,4,8,6,5] [] [] t170296 = true := by
  dsimp only [t170296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198103_ok]
  decide +kernel
def t170295 : CertTree := (.advance 0 3 t198102)
theorem t170295_ok : checkTreeNode 11 72 12 [2,1,9,8,7,0,4,0,6,5] [] [] t170295 = true := by
  dsimp only [t170295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198102_ok]
  decide +kernel
def t170294 : CertTree := (.advance 5 7 t198101)
theorem t170294_ok : checkTreeNode 11 72 12 [2,1,0,7,10,8,4,9,6,5] [] [] t170294 = true := by
  dsimp only [t170294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198101_ok]
  decide +kernel
def t170293 : CertTree := (.advance 0 3 t198100)
theorem t170293_ok : checkTreeNode 11 72 12 [2,1,9,7,8,0,4,0,6,5] [] [] t170293 = true := by
  dsimp only [t170293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198100_ok]
  decide +kernel
def t170292 : CertTree := (.branch false t198097 [(2,t198098),(4,t198099)])
theorem t170292_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,4,6,9,5] [] [] t170292 = true := by
  dsimp only [t170292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198097_ok,t198098_ok,t198099_ok]
  decide +kernel
def t170291 : CertTree := (.conflictDup 4 6 6 9)
theorem t170291_ok : checkTreeNode 11 72 12 [2,1,0,9,7,11,4,6,8,5] [] [] t170291 = true := by
  decide +kernel
def t170290 : CertTree := (.conflictDup 0 3 7 9)
theorem t170290_ok : checkTreeNode 11 72 12 [2,1,11,9,7,0,4,6,8,5] [] [] t170290 = true := by
  decide +kernel
def t170289 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170289_ok : checkTreeNode 11 72 12 [2,1,0,9,7,0,4,6,8,5] [11] [] t170289 = true := by
  decide +kernel
def t170288 : CertTree := (.conflictDup 3 5 8 10)
theorem t170288_ok : checkTreeNode 11 72 12 [2,1,0,9,7,8,4,6,11,5] [] [] t170288 = true := by
  decide +kernel
def t170287 : CertTree := (.conflictDup 1 3 5 7)
theorem t170287_ok : checkTreeNode 11 72 12 [2,1,11,9,7,8,4,6,0,5] [] [] t170287 = true := by
  decide +kernel
def t170286 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170286_ok : checkTreeNode 11 72 12 [2,1,0,9,7,8,4,6,0,5] [11] [] t170286 = true := by
  decide +kernel
def t170285 : CertTree := (.conflictDup 4 6 8 10)
theorem t170285_ok : checkTreeNode 11 72 12 [2,1,0,8,7,9,4,6,11,5] [] [] t170285 = true := by
  decide +kernel
def t170284 : CertTree := (.conflictDup 2 4 5 8)
theorem t170284_ok : checkTreeNode 11 72 12 [2,1,11,8,7,9,4,6,0,5] [] [] t170284 = true := by
  decide +kernel
def t170283 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170283_ok : checkTreeNode 11 72 12 [2,1,0,8,7,9,4,6,0,5] [11] [] t170283 = true := by
  decide +kernel
def t170282 : CertTree := (.branch false t198095 [(2,t198096)])
theorem t170282_ok : checkTreeNode 11 72 12 [2,1,0,7,9,11,4,6,8,5] [] [] t170282 = true := by
  dsimp only [t170282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198095_ok,t198096_ok]
  decide +kernel
def t170281 : CertTree := (.conflictDup 1 4 7 10)
theorem t170281_ok : checkTreeNode 11 72 12 [2,1,11,7,9,0,4,6,8,5] [] [] t170281 = true := by
  decide +kernel
def t170280 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170280_ok : checkTreeNode 11 72 12 [2,1,0,7,9,0,4,6,8,5] [11] [] t170280 = true := by
  decide +kernel
def t170279 : CertTree := (.conflictDup 4 6 6 9)
theorem t170279_ok : checkTreeNode 11 72 12 [2,1,0,7,11,8,4,6,9,5] [] [] t170279 = true := by
  decide +kernel
def t170278 : CertTree := (.conflictDup 0 3 8 10)
theorem t170278_ok : checkTreeNode 11 72 12 [2,1,11,7,0,8,4,6,9,5] [] [] t170278 = true := by
  decide +kernel
def t170277 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170277_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,4,6,9,5] [11] [] t170277 = true := by
  decide +kernel
def t170276 : CertTree := (.conflictDup 3 5 8 10)
theorem t170276_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,4,6,11,5] [] [] t170276 = true := by
  decide +kernel
def t170275 : CertTree := (.conflictDup 2 4 5 8)
theorem t170275_ok : checkTreeNode 11 72 12 [2,1,11,7,9,8,4,6,0,5] [] [] t170275 = true := by
  decide +kernel
def t170274 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170274_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,4,6,0,5] [11] [] t170274 = true := by
  decide +kernel
def t170273 : CertTree := (.conflictDup 4 6 7 9)
theorem t170273_ok : checkTreeNode 11 72 12 [2,1,0,7,8,9,4,6,11,5] [] [] t170273 = true := by
  decide +kernel
def t170272 : CertTree := (.conflictDup 1 4 5 8)
theorem t170272_ok : checkTreeNode 11 72 12 [2,1,11,7,8,9,4,6,0,5] [] [] t170272 = true := by
  decide +kernel
def t170271 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170271_ok : checkTreeNode 11 72 12 [2,1,0,7,8,9,4,6,0,5] [11] [] t170271 = true := by
  decide +kernel
def t170270 : CertTree := (.conflictDup 3 6 6 10)
theorem t170270_ok : checkTreeNode 11 72 12 [2,1,0,11,8,6,4,9,7,5] [] [] t170270 = true := by
  decide +kernel
def t170269 : CertTree := (.conflictDup 1 3 8 10)
theorem t170269_ok : checkTreeNode 11 72 12 [2,1,11,0,8,6,4,9,7,5] [] [] t170269 = true := by
  decide +kernel
def t170268 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170268_ok : checkTreeNode 11 72 12 [2,1,0,0,8,6,4,9,7,5] [11] [] t170268 = true := by
  decide +kernel
def t170267 : CertTree := (.conflictDup 3 6 7 10)
theorem t170267_ok : checkTreeNode 11 72 12 [2,1,0,9,8,6,4,11,7,5] [] [] t170267 = true := by
  decide +kernel
def t170266 : CertTree := (.conflictDup 1 3 8 10)
theorem t170266_ok : checkTreeNode 11 72 12 [2,1,11,9,8,6,4,0,7,5] [] [] t170266 = true := by
  decide +kernel
def t170265 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170265_ok : checkTreeNode 11 72 12 [2,1,0,9,8,6,4,0,7,5] [11] [] t170265 = true := by
  decide +kernel
def t170264 : CertTree := (.conflictDup 4 7 7 10)
theorem t170264_ok : checkTreeNode 11 72 12 [2,1,0,8,11,6,4,9,7,5] [] [] t170264 = true := by
  decide +kernel
def t170263 : CertTree := (.conflictDup 1 3 8 10)
theorem t170263_ok : checkTreeNode 11 72 12 [2,1,11,8,0,6,4,9,7,5] [] [] t170263 = true := by
  decide +kernel
def t170262 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170262_ok : checkTreeNode 11 72 12 [2,1,0,8,0,6,4,9,7,5] [11] [] t170262 = true := by
  decide +kernel
def t170261 : CertTree := (.conflictDup 3 6 7 10)
theorem t170261_ok : checkTreeNode 11 72 12 [2,1,0,8,9,6,4,11,7,5] [] [] t170261 = true := by
  decide +kernel
def t170260 : CertTree := (.conflictDup 1 3 8 10)
theorem t170260_ok : checkTreeNode 11 72 12 [2,1,11,8,9,6,4,0,7,5] [] [] t170260 = true := by
  decide +kernel
def t170259 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t170259_ok : checkTreeNode 11 72 12 [2,1,0,8,9,6,4,0,7,5] [11] [] t170259 = true := by
  decide +kernel
def t170258 : CertTree := (.branch false t198092 [(2,t198093),(4,t198094)])
theorem t170258_ok : checkTreeNode 11 72 12 [2,1,0,8,0,6,4,7,9,5] [] [] t170258 = true := by
  dsimp only [t170258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198092_ok,t198093_ok,t198094_ok]
  decide +kernel
def t170257 : CertTree := (.conflictDup 3 5 8 10)
theorem t170257_ok : checkTreeNode 11 72 12 [2,1,0,9,7,6,4,8,11,5] [] [] t170257 = true := by
  decide +kernel
def t170256 : CertTree := (.conflictDup 1 3 6 8)
theorem t170256_ok : checkTreeNode 11 72 12 [2,1,11,9,7,6,4,8,0,5] [] [] t170256 = true := by
  decide +kernel
def t170255 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170255_ok : checkTreeNode 11 72 12 [2,1,0,9,7,6,4,8,0,5] [11] [] t170255 = true := by
  decide +kernel
def t170254 : CertTree := (.conflictDup 3 7 7 10)
theorem t170254_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,4,11,9,5] [] [] t170254 = true := by
  decide +kernel
def t170253 : CertTree := (.conflictDup 0 3 8 10)
theorem t170253_ok : checkTreeNode 11 72 12 [2,1,11,8,7,6,4,0,9,5] [] [] t170253 = true := by
  decide +kernel
def t170252 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170252_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,4,0,9,5] [11] [] t170252 = true := by
  decide +kernel
def t170251 : CertTree := (.conflictDup 4 7 7 9)
theorem t170251_ok : checkTreeNode 11 72 12 [2,1,0,7,9,6,4,11,8,5] [] [] t170251 = true := by
  decide +kernel
def t170250 : CertTree := (.conflictDup 1 4 4 7)
theorem t170250_ok : checkTreeNode 11 72 12 [2,1,11,7,9,6,4,0,8,5] [] [] t170250 = true := by
  decide +kernel
def t170249 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170249_ok : checkTreeNode 11 72 12 [2,1,0,7,9,6,4,0,8,5] [11] [] t170249 = true := by
  decide +kernel
def t170248 : CertTree := (.conflictDup 4 6 7 9)
theorem t170248_ok : checkTreeNode 11 72 12 [2,1,0,7,11,6,4,8,9,5] [] [] t170248 = true := by
  decide +kernel
def t170247 : CertTree := (.conflictDup 0 3 8 10)
theorem t170247_ok : checkTreeNode 11 72 12 [2,1,11,7,0,6,4,8,9,5] [] [] t170247 = true := by
  decide +kernel
def t170246 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170246_ok : checkTreeNode 11 72 12 [2,1,0,7,0,6,4,8,9,5] [11] [] t170246 = true := by
  decide +kernel
def t170245 : CertTree := (.conflictDup 3 5 8 10)
theorem t170245_ok : checkTreeNode 11 72 12 [2,1,0,7,9,6,4,8,11,5] [] [] t170245 = true := by
  decide +kernel
def t170244 : CertTree := (.conflictDup 1 3 6 8)
theorem t170244_ok : checkTreeNode 11 72 12 [2,1,11,7,9,6,4,8,0,5] [] [] t170244 = true := by
  decide +kernel
def t170243 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170243_ok : checkTreeNode 11 72 12 [2,1,0,7,9,6,4,8,0,5] [11] [] t170243 = true := by
  decide +kernel
def t170242 : CertTree := (.conflictDup 3 7 7 10)
theorem t170242_ok : checkTreeNode 11 72 12 [2,1,0,7,8,6,4,9,11,5] [] [] t170242 = true := by
  decide +kernel
def t170241 : CertTree := (.conflictDup 1 4 5 8)
theorem t170241_ok : checkTreeNode 11 72 12 [2,1,11,7,8,6,4,9,0,5] [] [] t170241 = true := by
  decide +kernel
def t170240 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170240_ok : checkTreeNode 11 72 12 [2,1,0,7,8,6,4,9,0,5] [11] [] t170240 = true := by
  decide +kernel
def t134091 : CertTree := (.advance 8 10 t170296)
theorem t134091_ok : checkTreeNode 11 72 11 [2,1,0,10,7,9,4,8,6,5] [] [] t134091 = true := by
  dsimp only [t134091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170296_ok]
  decide +kernel
def t134090 : CertTree := (.conflictDup 1 3 8 10)
theorem t134090_ok : checkTreeNode 11 72 11 [2,1,10,0,7,9,4,8,6,5] [] [] t134090 = true := by
  decide +kernel
def t134089 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t134089_ok : checkTreeNode 11 72 11 [2,1,0,0,7,9,4,8,6,5] [10] [] t134089 = true := by
  decide +kernel
def t134088 : CertTree := (.conflictDup 5 7 7 9)
theorem t134088_ok : checkTreeNode 11 72 11 [2,1,0,9,7,10,4,8,6,5] [] [] t134088 = true := by
  decide +kernel
def t134087 : CertTree := (.conflictDup 1 3 8 10)
theorem t134087_ok : checkTreeNode 11 72 11 [2,1,10,9,7,0,4,8,6,5] [] [] t134087 = true := by
  decide +kernel
def t134086 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134086_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,4,8,6,5] [10] [] t134086 = true := by
  decide +kernel
def t134085 : CertTree := (.conflictDup 3 5 7 9)
theorem t134085_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,4,10,6,5] [] [] t134085 = true := by
  decide +kernel
def t134084 : CertTree := (.conflictDup 1 3 8 10)
theorem t134084_ok : checkTreeNode 11 72 11 [2,1,10,9,7,8,4,0,6,5] [] [] t134084 = true := by
  decide +kernel
def t134083 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134083_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,4,0,6,5] [10] [] t134083 = true := by
  decide +kernel
def t134082 : CertTree := (.conflictDup 4 6 7 9)
theorem t134082_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,4,10,6,5] [] [] t134082 = true := by
  decide +kernel
def t134081 : CertTree := (.conflictDup 1 3 8 10)
theorem t134081_ok : checkTreeNode 11 72 11 [2,1,10,8,7,9,4,0,6,5] [] [] t134081 = true := by
  decide +kernel
def t134080 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t134080_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,4,0,6,5] [10] [] t134080 = true := by
  decide +kernel
def t134079 : CertTree := (.advance 8 10 t170295)
theorem t134079_ok : checkTreeNode 11 72 11 [2,1,9,8,7,0,4,0,6,5] [] [] t134079 = true := by
  dsimp only [t134079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170295_ok]
  decide +kernel
def t134078 : CertTree := (.conflictDup 4 6 7 10)
theorem t134078_ok : checkTreeNode 11 72 11 [2,1,0,7,10,9,4,8,6,5] [] [] t134078 = true := by
  decide +kernel
def t134077 : CertTree := (.conflictDup 1 3 8 10)
theorem t134077_ok : checkTreeNode 11 72 11 [2,1,10,7,0,9,4,8,6,5] [] [] t134077 = true := by
  decide +kernel
def t134076 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134076_ok : checkTreeNode 11 72 11 [2,1,0,7,0,9,4,8,6,5] [10] [] t134076 = true := by
  decide +kernel
def t134075 : CertTree := (.conflictDup 4 6 7 10)
theorem t134075_ok : checkTreeNode 11 72 11 [2,1,0,7,9,10,4,8,6,5] [] [] t134075 = true := by
  decide +kernel
def t134074 : CertTree := (.conflictDup 1 3 8 10)
theorem t134074_ok : checkTreeNode 11 72 11 [2,1,10,7,9,0,4,8,6,5] [] [] t134074 = true := by
  decide +kernel
def t134073 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134073_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,4,8,6,5] [10] [] t134073 = true := by
  decide +kernel
def t134072 : CertTree := (.advance 8 10 t170294)
theorem t134072_ok : checkTreeNode 11 72 11 [2,1,0,7,10,8,4,9,6,5] [] [] t134072 = true := by
  dsimp only [t134072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170294_ok]
  decide +kernel
def t134071 : CertTree := (.conflictDup 1 3 8 10)
theorem t134071_ok : checkTreeNode 11 72 11 [2,1,10,7,0,8,4,9,6,5] [] [] t134071 = true := by
  decide +kernel
def t134070 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134070_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,4,9,6,5] [10] [] t134070 = true := by
  decide +kernel
def t134069 : CertTree := (.conflictDup 4 7 7 10)
theorem t134069_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,4,10,6,5] [] [] t134069 = true := by
  decide +kernel
def t134068 : CertTree := (.conflictDup 1 3 8 10)
theorem t134068_ok : checkTreeNode 11 72 11 [2,1,10,7,9,8,4,0,6,5] [] [] t134068 = true := by
  decide +kernel
def t134067 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t134067_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,4,0,6,5] [10] [] t134067 = true := by
  decide +kernel
def t134066 : CertTree := (.conflictDup 4 7 7 10)
theorem t134066_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,4,10,6,5] [] [] t134066 = true := by
  decide +kernel
def t134065 : CertTree := (.conflictDup 1 3 8 10)
theorem t134065_ok : checkTreeNode 11 72 11 [2,1,10,7,8,9,4,0,6,5] [] [] t134065 = true := by
  decide +kernel
def t134064 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t134064_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,4,0,6,5] [10] [] t134064 = true := by
  decide +kernel
def t134063 : CertTree := (.advance 8 10 t170293)
theorem t134063_ok : checkTreeNode 11 72 11 [2,1,9,7,8,0,4,0,6,5] [] [] t134063 = true := by
  dsimp only [t134063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170293_ok]
  decide +kernel
def t134062 : CertTree := (.advance 5 7 t170292)
theorem t134062_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,4,6,9,5] [] [] t134062 = true := by
  dsimp only [t134062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170292_ok]
  decide +kernel
def t134061 : CertTree := (.branch false t170289 [(2,t170290),(5,t170291)])
theorem t134061_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,4,6,8,5] [] [] t134061 = true := by
  dsimp only [t134061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170289_ok,t170290_ok,t170291_ok]
  decide +kernel
def t134060 : CertTree := (.branch false t170286 [(2,t170287),(8,t170288)])
theorem t134060_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,4,6,0,5] [] [] t134060 = true := by
  dsimp only [t134060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170286_ok,t170287_ok,t170288_ok]
  decide +kernel
def t134059 : CertTree := (.branch false t170283 [(2,t170284),(8,t170285)])
theorem t134059_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,4,6,0,5] [] [] t134059 = true := by
  dsimp only [t134059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170283_ok,t170284_ok,t170285_ok]
  decide +kernel
def t134058 : CertTree := (.branch false t170280 [(2,t170281),(5,t170282)])
theorem t134058_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,4,6,8,5] [] [] t134058 = true := by
  dsimp only [t134058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170280_ok,t170281_ok,t170282_ok]
  decide +kernel
def t134057 : CertTree := (.branch false t170277 [(2,t170278),(4,t170279)])
theorem t134057_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,4,6,9,5] [] [] t134057 = true := by
  dsimp only [t134057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170277_ok,t170278_ok,t170279_ok]
  decide +kernel
def t134056 : CertTree := (.branch false t170274 [(2,t170275),(8,t170276)])
theorem t134056_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,4,6,0,5] [] [] t134056 = true := by
  dsimp only [t134056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170274_ok,t170275_ok,t170276_ok]
  decide +kernel
def t134055 : CertTree := (.branch false t170271 [(2,t170272),(8,t170273)])
theorem t134055_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,4,6,0,5] [] [] t134055 = true := by
  dsimp only [t134055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170271_ok,t170272_ok,t170273_ok]
  decide +kernel
def t134054 : CertTree := (.branch false t170268 [(2,t170269),(3,t170270)])
theorem t134054_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,4,9,7,5] [] [] t134054 = true := by
  dsimp only [t134054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170268_ok,t170269_ok,t170270_ok]
  decide +kernel
def t134053 : CertTree := (.branch false t170265 [(2,t170266),(7,t170267)])
theorem t134053_ok : checkTreeNode 11 72 11 [2,1,0,9,8,6,4,0,7,5] [] [] t134053 = true := by
  dsimp only [t134053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170265_ok,t170266_ok,t170267_ok]
  decide +kernel
def t134052 : CertTree := (.branch false t170262 [(2,t170263),(4,t170264)])
theorem t134052_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,4,9,7,5] [] [] t134052 = true := by
  dsimp only [t134052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170262_ok,t170263_ok,t170264_ok]
  decide +kernel
def t134051 : CertTree := (.branch false t170259 [(2,t170260),(7,t170261)])
theorem t134051_ok : checkTreeNode 11 72 11 [2,1,0,8,9,6,4,0,7,5] [] [] t134051 = true := by
  dsimp only [t134051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170259_ok,t170260_ok,t170261_ok]
  decide +kernel
def t134050 : CertTree := (.advance 6 8 t170258)
theorem t134050_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,4,7,9,5] [] [] t134050 = true := by
  dsimp only [t134050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170258_ok]
  decide +kernel
def t134049 : CertTree := (.branch false t170255 [(2,t170256),(8,t170257)])
theorem t134049_ok : checkTreeNode 11 72 11 [2,1,0,9,7,6,4,8,0,5] [] [] t134049 = true := by
  dsimp only [t134049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170255_ok,t170256_ok,t170257_ok]
  decide +kernel
def t134048 : CertTree := (.branch false t170252 [(2,t170253),(7,t170254)])
theorem t134048_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,4,0,9,5] [] [] t134048 = true := by
  dsimp only [t134048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170252_ok,t170253_ok,t170254_ok]
  decide +kernel
def t134047 : CertTree := (.branch false t170249 [(2,t170250),(7,t170251)])
theorem t134047_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,4,0,8,5] [] [] t134047 = true := by
  dsimp only [t134047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170249_ok,t170250_ok,t170251_ok]
  decide +kernel
def t134046 : CertTree := (.branch false t170246 [(2,t170247),(4,t170248)])
theorem t134046_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,4,8,9,5] [] [] t134046 = true := by
  dsimp only [t134046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170246_ok,t170247_ok,t170248_ok]
  decide +kernel
def t134045 : CertTree := (.branch false t170243 [(2,t170244),(8,t170245)])
theorem t134045_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,4,8,0,5] [] [] t134045 = true := by
  dsimp only [t134045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170243_ok,t170244_ok,t170245_ok]
  decide +kernel
def t134044 : CertTree := (.branch false t170240 [(2,t170241),(8,t170242)])
theorem t134044_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,4,9,0,5] [] [] t134044 = true := by
  dsimp only [t134044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170240_ok,t170241_ok,t170242_ok]
  decide +kernel
def t94796 : CertTree := (.branch false t134089 [(2,t134090),(3,t134091)])
theorem t94796_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,4,8,6,5] [] [] t94796 = true := by
  dsimp only [t94796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134089_ok,t134090_ok,t134091_ok]
  decide +kernel
def t94795 : CertTree := (.branch false t134086 [(2,t134087),(5,t134088)])
theorem t94795_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,4,8,6,5] [] [] t94795 = true := by
  dsimp only [t94795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134086_ok,t134087_ok,t134088_ok]
  decide +kernel
def t94794 : CertTree := (.conflictDup 0 3 6 8)
theorem t94794_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,4,8,6,5] [] [] t94794 = true := by
  decide +kernel
def t94793 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94793_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,4,8,6,5] [9] [] t94793 = true := by
  decide +kernel
def t94792 : CertTree := (.conflictDup 4 6 7 9)
theorem t94792_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,4,9,6,5] [] [] t94792 = true := by
  decide +kernel
def t94791 : CertTree := (.branch false t134083 [(2,t134084),(7,t134085)])
theorem t94791_ok : checkTreeNode 11 72 10 [2,1,0,9,7,8,4,0,6,5] [] [] t94791 = true := by
  dsimp only [t94791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134083_ok,t134084_ok,t134085_ok]
  decide +kernel
def t94790 : CertTree := (.conflictDup 0 3 5 7)
theorem t94790_ok : checkTreeNode 11 72 10 [2,1,9,0,7,8,4,0,6,5] [] [] t94790 = true := by
  decide +kernel
def t94789 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94789_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,4,0,6,5] [9] [] t94789 = true := by
  decide +kernel
def t94788 : CertTree := (.conflictDup 3 5 7 9)
theorem t94788_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,4,9,6,5] [] [] t94788 = true := by
  decide +kernel
def t94787 : CertTree := (.branch false t134080 [(2,t134081),(7,t134082)])
theorem t94787_ok : checkTreeNode 11 72 10 [2,1,0,8,7,9,4,0,6,5] [] [] t94787 = true := by
  dsimp only [t94787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134080_ok,t134081_ok,t134082_ok]
  decide +kernel
def t94786 : CertTree := (.advance 1 3 t134079)
theorem t94786_ok : checkTreeNode 11 72 10 [2,1,9,8,7,0,4,0,6,5] [] [] t94786 = true := by
  dsimp only [t94786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134079_ok]
  decide +kernel
def t94785 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t94785_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,4,0,6,5] [9] [] t94785 = true := by
  decide +kernel
def t94784 : CertTree := (.branch false t134076 [(2,t134077),(4,t134078)])
theorem t94784_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,4,8,6,5] [] [] t94784 = true := by
  dsimp only [t94784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134076_ok,t134077_ok,t134078_ok]
  decide +kernel
def t94783 : CertTree := (.branch false t134073 [(2,t134074),(5,t134075)])
theorem t94783_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,4,8,6,5] [] [] t94783 = true := by
  dsimp only [t94783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134073_ok,t134074_ok,t134075_ok]
  decide +kernel
def t94782 : CertTree := (.conflictDup 0 4 7 10)
theorem t94782_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,4,8,6,5] [] [] t94782 = true := by
  decide +kernel
def t94781 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94781_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,4,8,6,5] [9] [] t94781 = true := by
  decide +kernel
def t94780 : CertTree := (.branch false t134070 [(2,t134071),(4,t134072)])
theorem t94780_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,4,9,6,5] [] [] t94780 = true := by
  dsimp only [t94780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134070_ok,t134071_ok,t134072_ok]
  decide +kernel
def t94779 : CertTree := (.branch false t134067 [(2,t134068),(7,t134069)])
theorem t94779_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,4,0,6,5] [] [] t94779 = true := by
  dsimp only [t94779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134067_ok,t134068_ok,t134069_ok]
  decide +kernel
def t94778 : CertTree := (.conflictDup 0 3 5 7)
theorem t94778_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,4,0,6,5] [] [] t94778 = true := by
  decide +kernel
def t94777 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t94777_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,4,0,6,5] [9] [] t94777 = true := by
  decide +kernel
def t94776 : CertTree := (.conflictDup 3 5 7 9)
theorem t94776_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,4,9,6,5] [] [] t94776 = true := by
  decide +kernel
def t94775 : CertTree := (.branch false t134064 [(2,t134065),(7,t134066)])
theorem t94775_ok : checkTreeNode 11 72 10 [2,1,0,7,8,9,4,0,6,5] [] [] t94775 = true := by
  dsimp only [t94775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134064_ok,t134065_ok,t134066_ok]
  decide +kernel
def t94774 : CertTree := (.advance 1 3 t134063)
theorem t94774_ok : checkTreeNode 11 72 10 [2,1,9,7,8,0,4,0,6,5] [] [] t94774 = true := by
  dsimp only [t94774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134063_ok]
  decide +kernel
def t94773 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t94773_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,4,0,6,5] [9] [] t94773 = true := by
  decide +kernel
def t94772 : CertTree := (.conflictDup 5 7 7 9)
theorem t94772_ok : checkTreeNode 11 72 10 [2,1,0,0,8,9,4,6,7,5] [] [] t94772 = true := by
  decide +kernel
def t94771 : CertTree := (.conflictDup 3 5 6 9)
theorem t94771_ok : checkTreeNode 11 72 10 [2,1,0,9,8,0,4,6,7,5] [] [] t94771 = true := by
  decide +kernel
def t94770 : CertTree := (.conflictDup 0 3 8 10)
theorem t94770_ok : checkTreeNode 11 72 10 [2,1,9,0,8,0,4,6,7,5] [] [] t94770 = true := by
  decide +kernel
def t94769 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94769_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,4,6,7,5] [9] [] t94769 = true := by
  decide +kernel
def t94768 : CertTree := (.conflictDup 5 7 7 9)
theorem t94768_ok : checkTreeNode 11 72 10 [2,1,0,8,0,9,4,6,7,5] [] [] t94768 = true := by
  decide +kernel
def t94767 : CertTree := (.conflictDup 3 5 6 9)
theorem t94767_ok : checkTreeNode 11 72 10 [2,1,0,8,9,0,4,6,7,5] [] [] t94767 = true := by
  decide +kernel
def t94766 : CertTree := (.conflictDup 0 3 8 10)
theorem t94766_ok : checkTreeNode 11 72 10 [2,1,9,8,0,0,4,6,7,5] [] [] t94766 = true := by
  decide +kernel
def t94765 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94765_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,4,6,7,5] [9] [] t94765 = true := by
  decide +kernel
def t94764 : CertTree := (.conflictDup 4 6 7 9)
theorem t94764_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,4,6,9,5] [] [] t94764 = true := by
  decide +kernel
def t94763 : CertTree := (.conflictDup 3 5 5 8)
theorem t94763_ok : checkTreeNode 11 72 10 [2,1,0,9,8,7,4,6,0,5] [] [] t94763 = true := by
  decide +kernel
def t94762 : CertTree := (.conflictDup 1 3 6 8)
theorem t94762_ok : checkTreeNode 11 72 10 [2,1,9,0,8,7,4,6,0,5] [] [] t94762 = true := by
  decide +kernel
def t94761 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94761_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,4,6,0,5] [9] [] t94761 = true := by
  decide +kernel
def t94760 : CertTree := (.advance 6 8 t134062)
theorem t94760_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,4,6,9,5] [] [] t94760 = true := by
  dsimp only [t94760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134062_ok]
  decide +kernel
def t94759 : CertTree := (.conflictDup 3 5 5 8)
theorem t94759_ok : checkTreeNode 11 72 10 [2,1,0,8,9,7,4,6,0,5] [] [] t94759 = true := by
  decide +kernel
def t94758 : CertTree := (.conflictDup 1 3 6 8)
theorem t94758_ok : checkTreeNode 11 72 10 [2,1,9,8,0,7,4,6,0,5] [] [] t94758 = true := by
  decide +kernel
def t94757 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94757_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,4,6,0,5] [9] [] t94757 = true := by
  decide +kernel
def t94756 : CertTree := (.conflictDup 5 7 8 10)
theorem t94756_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,4,6,8,5] [] [] t94756 = true := by
  decide +kernel
def t94755 : CertTree := (.advance 6 8 t134061)
theorem t94755_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,4,6,8,5] [] [] t94755 = true := by
  dsimp only [t94755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134061_ok]
  decide +kernel
def t94754 : CertTree := (.conflictDup 1 3 6 8)
theorem t94754_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,4,6,8,5] [] [] t94754 = true := by
  decide +kernel
def t94753 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94753_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,4,6,8,5] [9] [] t94753 = true := by
  decide +kernel
def t94752 : CertTree := (.conflictDup 4 6 7 9)
theorem t94752_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,4,6,9,5] [] [] t94752 = true := by
  decide +kernel
def t94751 : CertTree := (.advance 6 8 t134060)
theorem t94751_ok : checkTreeNode 11 72 10 [2,1,0,9,7,8,4,6,0,5] [] [] t94751 = true := by
  dsimp only [t94751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134060_ok]
  decide +kernel
def t94750 : CertTree := (.conflictDup 1 3 6 8)
theorem t94750_ok : checkTreeNode 11 72 10 [2,1,9,0,7,8,4,6,0,5] [] [] t94750 = true := by
  decide +kernel
def t94749 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94749_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,4,6,0,5] [9] [] t94749 = true := by
  decide +kernel
def t94748 : CertTree := (.conflictDup 3 5 7 9)
theorem t94748_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,4,6,9,5] [] [] t94748 = true := by
  decide +kernel
def t94747 : CertTree := (.advance 6 8 t134059)
theorem t94747_ok : checkTreeNode 11 72 10 [2,1,0,8,7,9,4,6,0,5] [] [] t94747 = true := by
  dsimp only [t94747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134059_ok]
  decide +kernel
def t94746 : CertTree := (.conflictDup 1 3 6 8)
theorem t94746_ok : checkTreeNode 11 72 10 [2,1,9,8,7,0,4,6,0,5] [] [] t94746 = true := by
  decide +kernel
def t94745 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94745_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,4,6,0,5] [9] [] t94745 = true := by
  decide +kernel
def t94744 : CertTree := (.conflictDup 5 7 8 10)
theorem t94744_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,4,6,8,5] [] [] t94744 = true := by
  decide +kernel
def t94743 : CertTree := (.advance 6 8 t134058)
theorem t94743_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,4,6,8,5] [] [] t94743 = true := by
  dsimp only [t94743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134058_ok]
  decide +kernel
def t94742 : CertTree := (.conflictDup 0 4 7 10)
theorem t94742_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,4,6,8,5] [] [] t94742 = true := by
  decide +kernel
def t94741 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94741_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,4,6,8,5] [9] [] t94741 = true := by
  decide +kernel
def t94740 : CertTree := (.advance 6 8 t134057)
theorem t94740_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,4,6,9,5] [] [] t94740 = true := by
  dsimp only [t94740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134057_ok]
  decide +kernel
def t94739 : CertTree := (.advance 6 8 t134056)
theorem t94739_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,4,6,0,5] [] [] t94739 = true := by
  dsimp only [t94739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134056_ok]
  decide +kernel
def t94738 : CertTree := (.conflictDup 1 3 6 8)
theorem t94738_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,4,6,0,5] [] [] t94738 = true := by
  decide +kernel
def t94737 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94737_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,4,6,0,5] [9] [] t94737 = true := by
  decide +kernel
def t94736 : CertTree := (.conflictDup 3 5 7 9)
theorem t94736_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,4,6,9,5] [] [] t94736 = true := by
  decide +kernel
def t94735 : CertTree := (.advance 6 8 t134055)
theorem t94735_ok : checkTreeNode 11 72 10 [2,1,0,7,8,9,4,6,0,5] [] [] t94735 = true := by
  dsimp only [t94735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134055_ok]
  decide +kernel
def t94734 : CertTree := (.conflictDup 1 3 6 8)
theorem t94734_ok : checkTreeNode 11 72 10 [2,1,9,7,8,0,4,6,0,5] [] [] t94734 = true := by
  decide +kernel
def t94733 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94733_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,4,6,0,5] [9] [] t94733 = true := by
  decide +kernel
def t94732 : CertTree := (.advance 5 7 t134054)
theorem t94732_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,4,9,7,5] [] [] t94732 = true := by
  dsimp only [t94732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134054_ok]
  decide +kernel
def t94731 : CertTree := (.advance 5 7 t134053)
theorem t94731_ok : checkTreeNode 11 72 10 [2,1,0,9,8,6,4,0,7,5] [] [] t94731 = true := by
  dsimp only [t94731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134053_ok]
  decide +kernel
def t94730 : CertTree := (.conflictDup 0 3 8 10)
theorem t94730_ok : checkTreeNode 11 72 10 [2,1,9,0,8,6,4,0,7,5] [] [] t94730 = true := by
  decide +kernel
def t94729 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94729_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,4,0,7,5] [9] [] t94729 = true := by
  decide +kernel
def t94728 : CertTree := (.advance 5 7 t134052)
theorem t94728_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,4,9,7,5] [] [] t94728 = true := by
  dsimp only [t94728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134052_ok]
  decide +kernel
def t94727 : CertTree := (.advance 5 7 t134051)
theorem t94727_ok : checkTreeNode 11 72 10 [2,1,0,8,9,6,4,0,7,5] [] [] t94727 = true := by
  dsimp only [t94727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134051_ok]
  decide +kernel
def t94726 : CertTree := (.conflictDup 0 3 8 10)
theorem t94726_ok : checkTreeNode 11 72 10 [2,1,9,8,0,6,4,0,7,5] [] [] t94726 = true := by
  decide +kernel
def t94725 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t94725_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,4,0,7,5] [9] [] t94725 = true := by
  decide +kernel
def t94724 : CertTree := (.conflictDup 4 6 8 10)
theorem t94724_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,4,7,9,5] [] [] t94724 = true := by
  decide +kernel
def t94723 : CertTree := (.conflictDup 3 5 5 8)
theorem t94723_ok : checkTreeNode 11 72 10 [2,1,0,9,8,6,4,7,0,5] [] [] t94723 = true := by
  decide +kernel
def t94722 : CertTree := (.conflictDup 1 3 5 7)
theorem t94722_ok : checkTreeNode 11 72 10 [2,1,9,0,8,6,4,7,0,5] [] [] t94722 = true := by
  decide +kernel
def t94721 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94721_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,4,7,0,5] [9] [] t94721 = true := by
  decide +kernel
def t94720 : CertTree := (.advance 5 7 t134050)
theorem t94720_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,4,7,9,5] [] [] t94720 = true := by
  dsimp only [t94720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134050_ok]
  decide +kernel
def t94719 : CertTree := (.conflictDup 3 5 5 8)
theorem t94719_ok : checkTreeNode 11 72 10 [2,1,0,8,9,6,4,7,0,5] [] [] t94719 = true := by
  decide +kernel
def t94718 : CertTree := (.conflictDup 2 4 5 8)
theorem t94718_ok : checkTreeNode 11 72 10 [2,1,9,8,0,6,4,7,0,5] [] [] t94718 = true := by
  decide +kernel
def t94717 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94717_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,4,7,0,5] [9] [] t94717 = true := by
  decide +kernel
def t94716 : CertTree := (.conflictDup 4 7 7 9)
theorem t94716_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,4,8,9,5] [] [] t94716 = true := by
  decide +kernel
def t94715 : CertTree := (.advance 5 7 t134049)
theorem t94715_ok : checkTreeNode 11 72 10 [2,1,0,9,7,6,4,8,0,5] [] [] t94715 = true := by
  dsimp only [t94715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134049_ok]
  decide +kernel
def t94714 : CertTree := (.conflictDup 0 3 6 8)
theorem t94714_ok : checkTreeNode 11 72 10 [2,1,9,0,7,6,4,8,0,5] [] [] t94714 = true := by
  decide +kernel
def t94713 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94713_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,4,8,0,5] [9] [] t94713 = true := by
  decide +kernel
def t94712 : CertTree := (.advance 5 7 t134048)
theorem t94712_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,4,0,9,5] [] [] t94712 = true := by
  dsimp only [t94712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134048_ok]
  decide +kernel
def t94711 : CertTree := (.conflictDup 4 6 6 8)
theorem t94711_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,4,9,0,5] [] [] t94711 = true := by
  decide +kernel
def t94710 : CertTree := (.conflictDup 1 3 5 7)
theorem t94710_ok : checkTreeNode 11 72 10 [2,1,9,8,7,6,4,0,0,5] [] [] t94710 = true := by
  decide +kernel
def t94709 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94709_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,4,0,0,5] [9] [] t94709 = true := by
  decide +kernel
def t94708 : CertTree := (.conflictDup 6 8 8 10)
theorem t94708_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,4,9,8,5] [] [] t94708 = true := by
  decide +kernel
def t94707 : CertTree := (.advance 5 7 t134047)
theorem t94707_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,4,0,8,5] [] [] t94707 = true := by
  dsimp only [t94707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134047_ok]
  decide +kernel
def t94706 : CertTree := (.conflictDup 1 3 5 7)
theorem t94706_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,4,0,8,5] [] [] t94706 = true := by
  decide +kernel
def t94705 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94705_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,4,0,8,5] [9] [] t94705 = true := by
  decide +kernel
def t94704 : CertTree := (.advance 5 7 t134046)
theorem t94704_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,4,8,9,5] [] [] t94704 = true := by
  dsimp only [t94704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134046_ok]
  decide +kernel
def t94703 : CertTree := (.advance 5 7 t134045)
theorem t94703_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,4,8,0,5] [] [] t94703 = true := by
  dsimp only [t94703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134045_ok]
  decide +kernel
def t94702 : CertTree := (.conflictDup 0 3 6 8)
theorem t94702_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,4,8,0,5] [] [] t94702 = true := by
  decide +kernel
def t94701 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94701_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,4,8,0,5] [9] [] t94701 = true := by
  decide +kernel
def t94700 : CertTree := (.conflictDup 4 6 8 10)
theorem t94700_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,4,0,9,5] [] [] t94700 = true := by
  decide +kernel
def t94699 : CertTree := (.advance 5 7 t134044)
theorem t94699_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,4,9,0,5] [] [] t94699 = true := by
  dsimp only [t94699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134044_ok]
  decide +kernel
def t94698 : CertTree := (.conflictDup 1 3 5 7)
theorem t94698_ok : checkTreeNode 11 72 10 [2,1,9,7,8,6,4,0,0,5] [] [] t94698 = true := by
  decide +kernel
def t94697 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94697_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,4,0,0,5] [9] [] t94697 = true := by
  decide +kernel
def t57725 : CertTree := (.branch false t94793 [(2,t94794),(3,t94795),(5,t94796)])
theorem t57725_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,8,6,5] [] [] t57725 = true := by
  dsimp only [t57725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94793_ok,t94794_ok,t94795_ok,t94796_ok]
  decide +kernel
def t57724 : CertTree := (.branch false t94789 [(2,t94790),(3,t94791),(7,t94792)])
theorem t57724_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,4,0,6,5] [] [] t57724 = true := by
  dsimp only [t57724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94789_ok,t94790_ok,t94791_ok,t94792_ok]
  decide +kernel
def t57723 : CertTree := (.branch false t94785 [(2,t94786),(5,t94787),(7,t94788)])
theorem t57723_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,4,0,6,5] [] [] t57723 = true := by
  dsimp only [t57723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94785_ok,t94786_ok,t94787_ok,t94788_ok]
  decide +kernel
def t57722 : CertTree := (.conflictDup 0 3 8 10)
theorem t57722_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,4,0,6,5] [] [] t57722 = true := by
  decide +kernel
def t57721 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t57721_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,0,6,5] [8] [] t57721 = true := by
  decide +kernel
def t57720 : CertTree := (.branch false t94781 [(2,t94782),(4,t94783),(5,t94784)])
theorem t57720_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,8,6,5] [] [] t57720 = true := by
  dsimp only [t57720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94781_ok,t94782_ok,t94783_ok,t94784_ok]
  decide +kernel
def t57719 : CertTree := (.branch false t94777 [(2,t94778),(4,t94779),(7,t94780)])
theorem t57719_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,4,0,6,5] [] [] t57719 = true := by
  dsimp only [t57719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94777_ok,t94778_ok,t94779_ok,t94780_ok]
  decide +kernel
def t57718 : CertTree := (.branch false t94773 [(2,t94774),(5,t94775),(7,t94776)])
theorem t57718_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,4,0,6,5] [] [] t57718 = true := by
  dsimp only [t57718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94773_ok,t94774_ok,t94775_ok,t94776_ok]
  decide +kernel
def t57717 : CertTree := (.conflictDup 0 3 8 10)
theorem t57717_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,4,0,6,5] [] [] t57717 = true := by
  decide +kernel
def t57716 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t57716_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,0,6,5] [8] [] t57716 = true := by
  decide +kernel
def t57715 : CertTree := (.conflictDup 5 7 8 10)
theorem t57715_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,4,6,7,5] [] [] t57715 = true := by
  decide +kernel
def t57714 : CertTree := (.branch false t94769 [(2,t94770),(3,t94771),(5,t94772)])
theorem t57714_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,4,6,7,5] [] [] t57714 = true := by
  dsimp only [t57714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94769_ok,t94770_ok,t94771_ok,t94772_ok]
  decide +kernel
def t57713 : CertTree := (.branch false t94765 [(2,t94766),(4,t94767),(5,t94768)])
theorem t57713_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,4,6,7,5] [] [] t57713 = true := by
  dsimp only [t57713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94765_ok,t94766_ok,t94767_ok,t94768_ok]
  decide +kernel
def t57712 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t57712_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,4,6,7,5] [] [] t57712 = true := by
  decide +kernel
def t57711 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t57711_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,4,6,7,5] [8] [] t57711 = true := by
  decide +kernel
def t57710 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t57710_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,4,6,8,5] [] [] t57710 = true := by
  decide +kernel
def t57709 : CertTree := (.branch false t94761 [(2,t94762),(3,t94763),(8,t94764)])
theorem t57709_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,4,6,0,5] [] [] t57709 = true := by
  dsimp only [t57709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94761_ok,t94762_ok,t94763_ok,t94764_ok]
  decide +kernel
def t57708 : CertTree := (.branch false t94757 [(2,t94758),(4,t94759),(8,t94760)])
theorem t57708_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,4,6,0,5] [] [] t57708 = true := by
  dsimp only [t57708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94757_ok,t94758_ok,t94759_ok,t94760_ok]
  decide +kernel
def t57707 : CertTree := (.conflictDup 0 3 5 7)
theorem t57707_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,4,6,0,5] [] [] t57707 = true := by
  decide +kernel
def t57706 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57706_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,4,6,0,5] [8] [] t57706 = true := by
  decide +kernel
def t57705 : CertTree := (.branch false t94753 [(2,t94754),(3,t94755),(5,t94756)])
theorem t57705_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,6,8,5] [] [] t57705 = true := by
  dsimp only [t57705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94753_ok,t94754_ok,t94755_ok,t94756_ok]
  decide +kernel
def t57704 : CertTree := (.branch false t94749 [(2,t94750),(3,t94751),(8,t94752)])
theorem t57704_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,4,6,0,5] [] [] t57704 = true := by
  dsimp only [t57704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94749_ok,t94750_ok,t94751_ok,t94752_ok]
  decide +kernel
def t57703 : CertTree := (.branch false t94745 [(2,t94746),(5,t94747),(8,t94748)])
theorem t57703_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,4,6,0,5] [] [] t57703 = true := by
  dsimp only [t57703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94745_ok,t94746_ok,t94747_ok,t94748_ok]
  decide +kernel
def t57702 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t57702_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,4,6,0,5] [] [] t57702 = true := by
  decide +kernel
def t57701 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57701_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,6,0,5] [8] [] t57701 = true := by
  decide +kernel
def t57700 : CertTree := (.branch false t94741 [(2,t94742),(4,t94743),(5,t94744)])
theorem t57700_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,6,8,5] [] [] t57700 = true := by
  dsimp only [t57700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94741_ok,t94742_ok,t94743_ok,t94744_ok]
  decide +kernel
def t57699 : CertTree := (.branch false t94737 [(2,t94738),(4,t94739),(8,t94740)])
theorem t57699_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,4,6,0,5] [] [] t57699 = true := by
  dsimp only [t57699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94737_ok,t94738_ok,t94739_ok,t94740_ok]
  decide +kernel
def t57698 : CertTree := (.branch false t94733 [(2,t94734),(5,t94735),(8,t94736)])
theorem t57698_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,4,6,0,5] [] [] t57698 = true := by
  dsimp only [t57698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94733_ok,t94734_ok,t94735_ok,t94736_ok]
  decide +kernel
def t57697 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t57697_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,4,6,0,5] [] [] t57697 = true := by
  decide +kernel
def t57696 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57696_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,6,0,5] [8] [] t57696 = true := by
  decide +kernel
def t57695 : CertTree := (.conflictDup 6 8 8 10)
theorem t57695_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,4,8,7,5] [] [] t57695 = true := by
  decide +kernel
def t57694 : CertTree := (.branch false t94729 [(2,t94730),(3,t94731),(7,t94732)])
theorem t57694_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,4,0,7,5] [] [] t57694 = true := by
  dsimp only [t57694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94729_ok,t94730_ok,t94731_ok,t94732_ok]
  decide +kernel
def t57693 : CertTree := (.branch false t94725 [(2,t94726),(4,t94727),(7,t94728)])
theorem t57693_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,4,0,7,5] [] [] t57693 = true := by
  dsimp only [t57693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94725_ok,t94726_ok,t94727_ok,t94728_ok]
  decide +kernel
def t57692 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t57692_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,4,0,7,5] [] [] t57692 = true := by
  decide +kernel
def t57691 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t57691_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,4,0,7,5] [8] [] t57691 = true := by
  decide +kernel
def t57690 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t57690_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,4,7,8,5] [] [] t57690 = true := by
  decide +kernel
def t57689 : CertTree := (.branch false t94721 [(2,t94722),(3,t94723),(8,t94724)])
theorem t57689_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,4,7,0,5] [] [] t57689 = true := by
  dsimp only [t57689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94721_ok,t94722_ok,t94723_ok,t94724_ok]
  decide +kernel
def t57688 : CertTree := (.branch false t94717 [(2,t94718),(4,t94719),(8,t94720)])
theorem t57688_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,4,7,0,5] [] [] t57688 = true := by
  dsimp only [t57688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94717_ok,t94718_ok,t94719_ok,t94720_ok]
  decide +kernel
def t57687 : CertTree := (.conflictDup 0 3 6 8)
theorem t57687_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,4,7,0,5] [] [] t57687 = true := by
  decide +kernel
def t57686 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57686_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,4,7,0,5] [8] [] t57686 = true := by
  decide +kernel
def t57685 : CertTree := (.conflictDup 4 6 8 10)
theorem t57685_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,4,0,8,5] [] [] t57685 = true := by
  decide +kernel
def t57684 : CertTree := (.branch false t94713 [(2,t94714),(3,t94715),(8,t94716)])
theorem t57684_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,4,8,0,5] [] [] t57684 = true := by
  dsimp only [t57684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94713_ok,t94714_ok,t94715_ok,t94716_ok]
  decide +kernel
def t57683 : CertTree := (.branch false t94709 [(2,t94710),(7,t94711),(8,t94712)])
theorem t57683_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,4,0,0,5] [] [] t57683 = true := by
  dsimp only [t57683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94709_ok,t94710_ok,t94711_ok,t94712_ok]
  decide +kernel
def t57682 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t57682_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,4,0,0,5] [] [] t57682 = true := by
  decide +kernel
def t57681 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57681_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,4,0,0,5] [8] [] t57681 = true := by
  decide +kernel
def t57680 : CertTree := (.branch false t94705 [(2,t94706),(4,t94707),(7,t94708)])
theorem t57680_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,4,0,8,5] [] [] t57680 = true := by
  dsimp only [t57680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94705_ok,t94706_ok,t94707_ok,t94708_ok]
  decide +kernel
def t57679 : CertTree := (.branch false t94701 [(2,t94702),(4,t94703),(8,t94704)])
theorem t57679_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,4,8,0,5] [] [] t57679 = true := by
  dsimp only [t57679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94701_ok,t94702_ok,t94703_ok,t94704_ok]
  decide +kernel
def t57678 : CertTree := (.branch false t94697 [(2,t94698),(7,t94699),(8,t94700)])
theorem t57678_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,4,0,0,5] [] [] t57678 = true := by
  dsimp only [t57678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94697_ok,t94698_ok,t94699_ok,t94700_ok]
  decide +kernel
def t57677 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t57677_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,4,0,0,5] [] [] t57677 = true := by
  decide +kernel
def t57676 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57676_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,4,0,0,5] [8] [] t57676 = true := by
  decide +kernel
def t29585 : CertTree := (.conflictDup 6 8 8 10)
theorem t29585_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,7,6,5] [] [] t29585 = true := by
  decide +kernel
def t29584 : CertTree := (.conflictDup 5 7 8 10)
theorem t29584_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,4,0,6,5] [] [] t29584 = true := by
  decide +kernel
def t29583 : CertTree := (.branch false t57721 [(2,t57722),(3,t57723),(5,t57724),(7,t57725)])
theorem t29583_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,4,0,6,5] [] [] t29583 = true := by
  dsimp only [t29583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57721_ok,t57722_ok,t57723_ok,t57724_ok,t57725_ok]
  decide +kernel
def t29582 : CertTree := (.branch false t57716 [(2,t57717),(4,t57718),(5,t57719),(7,t57720)])
theorem t29582_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,4,0,6,5] [] [] t29582 = true := by
  dsimp only [t29582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57716_ok,t57717_ok,t57718_ok,t57719_ok,t57720_ok]
  decide +kernel
def t29581 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t29581_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,4,0,6,5] [] [] t29581 = true := by
  decide +kernel
def t29580 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t29580_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,0,6,5] [7] [] t29580 = true := by
  decide +kernel
def t29579 : CertTree := (.branch false t57711 [(2,t57712),(3,t57713),(4,t57714),(5,t57715)])
theorem t29579_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,6,7,5] [] [] t29579 = true := by
  dsimp only [t29579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57711_ok,t57712_ok,t57713_ok,t57714_ok,t57715_ok]
  decide +kernel
def t29578 : CertTree := (.branch false t57706 [(2,t57707),(3,t57708),(4,t57709),(8,t57710)])
theorem t29578_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,4,6,0,5] [] [] t29578 = true := by
  dsimp only [t29578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57706_ok,t57707_ok,t57708_ok,t57709_ok,t57710_ok]
  decide +kernel
def t29577 : CertTree := (.branch false t57701 [(2,t57702),(3,t57703),(5,t57704),(8,t57705)])
theorem t29577_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,4,6,0,5] [] [] t29577 = true := by
  dsimp only [t29577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57701_ok,t57702_ok,t57703_ok,t57704_ok,t57705_ok]
  decide +kernel
def t29576 : CertTree := (.branch false t57696 [(2,t57697),(4,t57698),(5,t57699),(8,t57700)])
theorem t29576_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,4,6,0,5] [] [] t29576 = true := by
  dsimp only [t29576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57696_ok,t57697_ok,t57698_ok,t57699_ok,t57700_ok]
  decide +kernel
def t29575 : CertTree := (.conflictDup 0 3 6 8)
theorem t29575_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,4,6,0,5] [] [] t29575 = true := by
  decide +kernel
def t29574 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t29574_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,6,0,5] [7] [] t29574 = true := by
  decide +kernel
def t29573 : CertTree := (.branch false t57691 [(2,t57692),(3,t57693),(4,t57694),(7,t57695)])
theorem t29573_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,4,0,7,5] [] [] t29573 = true := by
  dsimp only [t29573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57691_ok,t57692_ok,t57693_ok,t57694_ok,t57695_ok]
  decide +kernel
def t29572 : CertTree := (.branch false t57686 [(2,t57687),(3,t57688),(4,t57689),(8,t57690)])
theorem t29572_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,4,7,0,5] [] [] t29572 = true := by
  dsimp only [t29572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57686_ok,t57687_ok,t57688_ok,t57689_ok,t57690_ok]
  decide +kernel
def t29571 : CertTree := (.branch false t57681 [(2,t57682),(3,t57683),(7,t57684),(8,t57685)])
theorem t29571_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,4,0,0,5] [] [] t29571 = true := by
  dsimp only [t29571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57681_ok,t57682_ok,t57683_ok,t57684_ok,t57685_ok]
  decide +kernel
def t29570 : CertTree := (.branch false t57676 [(2,t57677),(4,t57678),(7,t57679),(8,t57680)])
theorem t29570_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,4,0,0,5] [] [] t29570 = true := by
  dsimp only [t29570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57676_ok,t57677_ok,t57678_ok,t57679_ok,t57680_ok]
  decide +kernel
def t29569 : CertTree := (.conflictDup 0 3 5 7)
theorem t29569_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,4,0,0,5] [] [] t29569 = true := by
  decide +kernel
def t29568 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t29568_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,4,0,0,5] [7] [] t29568 = true := by
  decide +kernel
def t12292 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t12292_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,0,4,0,5] [] [] t12292 = true := by
  decide +kernel
def t12291 : CertTree := (.dual 30 [(1,p 0x2a525055544f34518828c2),(2,p 0x2a52505513cd2c418820c2),(2,p 0x2a52503cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t12291_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,4,0,5] [6] [] t12291 = true := by
  decide +kernel
def t12255 : CertTree := (.branch false t29580 [(2,t29581),(3,t29582),(4,t29583),(5,t29584),(7,t29585)])
theorem t12255_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,0,6,5] [] [] t12255 = true := by
  dsimp only [t12255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29580_ok,t29581_ok,t29582_ok,t29583_ok,t29584_ok,t29585_ok]
  decide +kernel
def t12254 : CertTree := (.branch false t29574 [(2,t29575),(3,t29576),(4,t29577),(5,t29578),(8,t29579)])
theorem t12254_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,6,0,5] [] [] t12254 = true := by
  dsimp only [t12254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29574_ok,t29575_ok,t29576_ok,t29577_ok,t29578_ok,t29579_ok]
  decide +kernel
def t12253 : CertTree := (.branch false t29568 [(2,t29569),(3,t29570),(4,t29571),(7,t29572),(8,t29573)])
theorem t12253_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,4,0,0,5] [] [] t12253 = true := by
  dsimp only [t12253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29568_ok,t29569_ok,t29570_ok,t29571_ok,t29572_ok,t29573_ok]
  decide +kernel
end Pure11L72
