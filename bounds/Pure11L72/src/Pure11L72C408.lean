import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228564 : CertTree := (.conflictDup 4 6 6 10)
theorem t228564_ok : checkTreeNode 11 72 17 [1,10,13,2,5,16,3,6,8,4] [] [] t228564 = true := by
  decide +kernel
def t228563 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t228563_ok : checkTreeNode 11 72 17 [1,10,13,2,5,0,3,6,8,4] [16] [] t228563 = true := by
  decide +kernel
def t225987 : CertTree := (.branch false t228563 [(5,t228564)])
theorem t225987_ok : checkTreeNode 11 72 16 [1,10,13,2,5,0,3,6,8,4] [] [] t225987 = true := by
  dsimp only [t225987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228563_ok,t228564_ok]
  decide +kernel
def t220609 : CertTree := (.advance 2 4 t225987)
theorem t220609_ok : checkTreeNode 11 72 15 [1,10,13,2,5,0,3,6,8,4] [] [] t220609 = true := by
  dsimp only [t220609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225987_ok]
  decide +kernel
def t220602 : CertTree := (.conflictDup 3 7 7 10)
theorem t220602_ok : checkTreeNode 11 72 15 [1,6,0,2,10,3,8,14,5,4] [] [] t220602 = true := by
  decide +kernel
def t220601 : CertTree := (.conflictDup 0 3 4 7)
theorem t220601_ok : checkTreeNode 11 72 15 [1,6,14,2,10,3,8,0,5,4] [] [] t220601 = true := by
  decide +kernel
def t220600 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t220600_ok : checkTreeNode 11 72 15 [1,6,0,2,10,3,8,0,5,4] [14] [] t220600 = true := by
  decide +kernel
def t220599 : CertTree := (.conflictDup 5 7 7 9)
theorem t220599_ok : checkTreeNode 11 72 15 [1,6,0,2,8,3,14,12,5,4] [] [] t220599 = true := by
  decide +kernel
def t220598 : CertTree := (.conflictDup 0 3 7 10)
theorem t220598_ok : checkTreeNode 11 72 15 [1,6,14,2,8,3,0,12,5,4] [] [] t220598 = true := by
  decide +kernel
def t220597 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t220597_ok : checkTreeNode 11 72 15 [1,6,0,2,8,3,0,12,5,4] [14] [] t220597 = true := by
  decide +kernel
def t220596 : CertTree := (.conflictDup 4 7 7 10)
theorem t220596_ok : checkTreeNode 11 72 15 [1,6,0,2,8,3,12,14,5,4] [] [] t220596 = true := by
  decide +kernel
def t220595 : CertTree := (.conflictDup 0 4 4 7)
theorem t220595_ok : checkTreeNode 11 72 15 [1,6,14,2,8,3,12,0,5,4] [] [] t220595 = true := by
  decide +kernel
def t220594 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220594_ok : checkTreeNode 11 72 15 [1,6,0,2,8,3,12,0,5,4] [14] [] t220594 = true := by
  decide +kernel
def t208395 : CertTree := (.conflictDup 4 6 7 10)
theorem t208395_ok : checkTreeNode 11 72 14 [1,10,0,2,5,13,3,6,8,4] [] [] t208395 = true := by
  decide +kernel
def t208394 : CertTree := (.advance 7 9 t220609)
theorem t208394_ok : checkTreeNode 11 72 14 [1,10,13,2,5,0,3,6,8,4] [] [] t208394 = true := by
  dsimp only [t208394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220609_ok]
  decide +kernel
def t208393 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208393_ok : checkTreeNode 11 72 14 [1,10,0,2,5,0,3,6,8,4] [13] [] t208393 = true := by
  decide +kernel
def t208392 : CertTree := (.conflictDup 0 3 6 8)
theorem t208392_ok : checkTreeNode 11 72 14 [1,10,5,2,0,6,3,13,8,4] [] [] t208392 = true := by
  decide +kernel
def t208391 : CertTree := (.conflictDup 1 3 3 5)
theorem t208391_ok : checkTreeNode 11 72 14 [1,10,5,2,13,6,3,0,8,4] [] [] t208391 = true := by
  decide +kernel
def t208390 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208390_ok : checkTreeNode 11 72 14 [1,10,5,2,0,6,3,0,8,4] [13] [] t208390 = true := by
  decide +kernel
def t208389 : CertTree := (.conflictDup 5 7 7 9)
theorem t208389_ok : checkTreeNode 11 72 14 [1,5,0,2,8,13,3,9,7,4] [] [] t208389 = true := by
  decide +kernel
def t208388 : CertTree := (.conflictDup 1 4 7 10)
theorem t208388_ok : checkTreeNode 11 72 14 [1,5,13,2,8,0,3,9,7,4] [] [] t208388 = true := by
  decide +kernel
def t208387 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208387_ok : checkTreeNode 11 72 14 [1,5,0,2,8,0,3,9,7,4] [13] [] t208387 = true := by
  decide +kernel
def t208386 : CertTree := (.conflictDup 4 7 7 9)
theorem t208386_ok : checkTreeNode 11 72 14 [1,5,0,2,8,9,3,13,7,4] [] [] t208386 = true := by
  decide +kernel
def t208385 : CertTree := (.conflictDup 1 4 4 7)
theorem t208385_ok : checkTreeNode 11 72 14 [1,5,13,2,8,9,3,0,7,4] [] [] t208385 = true := by
  decide +kernel
def t208384 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208384_ok : checkTreeNode 11 72 14 [1,5,0,2,8,9,3,0,7,4] [13] [] t208384 = true := by
  decide +kernel
def t208383 : CertTree := (.conflictDup 4 6 6 10)
theorem t208383_ok : checkTreeNode 11 72 14 [1,5,0,2,9,13,3,7,8,4] [] [] t208383 = true := by
  decide +kernel
def t208382 : CertTree := (.conflictDup 0 3 7 10)
theorem t208382_ok : checkTreeNode 11 72 14 [1,5,13,2,9,0,3,7,8,4] [] [] t208382 = true := by
  decide +kernel
def t208381 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208381_ok : checkTreeNode 11 72 14 [1,5,0,2,9,0,3,7,8,4] [13] [] t208381 = true := by
  decide +kernel
def t208380 : CertTree := (.conflictDup 3 7 7 9)
theorem t208380_ok : checkTreeNode 11 72 14 [1,5,0,2,9,7,3,13,8,4] [] [] t208380 = true := by
  decide +kernel
def t208379 : CertTree := (.conflictDup 0 3 4 7)
theorem t208379_ok : checkTreeNode 11 72 14 [1,5,13,2,9,7,3,0,8,4] [] [] t208379 = true := by
  decide +kernel
def t208378 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208378_ok : checkTreeNode 11 72 14 [1,5,0,2,9,7,3,0,8,4] [13] [] t208378 = true := by
  decide +kernel
def t208352 : CertTree := (.conflictDup 1 4 6 8)
theorem t208352_ok : checkTreeNode 11 72 14 [1,7,10,2,0,3,13,6,5,4] [] [] t208352 = true := by
  decide +kernel
def t208351 : CertTree := (.conflictDup 3 5 7 10)
theorem t208351_ok : checkTreeNode 11 72 14 [1,7,10,2,13,3,0,6,5,4] [] [] t208351 = true := by
  decide +kernel
def t208350 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t208350_ok : checkTreeNode 11 72 14 [1,7,10,2,0,3,0,6,5,4] [13] [] t208350 = true := by
  decide +kernel
def t208349 : CertTree := (.conflictDup 0 3 7 9)
theorem t208349_ok : checkTreeNode 11 72 14 [1,11,6,2,0,3,7,13,5,4] [] [] t208349 = true := by
  decide +kernel
def t208348 : CertTree := (.conflictDup 0 3 3 6)
theorem t208348_ok : checkTreeNode 11 72 14 [1,11,6,2,13,3,7,0,5,4] [] [] t208348 = true := by
  decide +kernel
def t208347 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208347_ok : checkTreeNode 11 72 14 [1,11,6,2,0,3,7,0,5,4] [13] [] t208347 = true := by
  decide +kernel
def t208346 : CertTree := (.branch false t220600 [(2,t220601),(7,t220602)])
theorem t208346_ok : checkTreeNode 11 72 14 [1,6,0,2,10,3,8,0,5,4] [] [] t208346 = true := by
  dsimp only [t208346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220600_ok,t220601_ok,t220602_ok]
  decide +kernel
def t208345 : CertTree := (.conflictDup 1 4 7 9)
theorem t208345_ok : checkTreeNode 11 72 14 [1,6,10,2,0,3,8,13,5,4] [] [] t208345 = true := by
  decide +kernel
def t208344 : CertTree := (.conflictDup 1 3 4 6)
theorem t208344_ok : checkTreeNode 11 72 14 [1,6,10,2,13,3,8,0,5,4] [] [] t208344 = true := by
  decide +kernel
def t208343 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t208343_ok : checkTreeNode 11 72 14 [1,6,10,2,0,3,8,0,5,4] [13] [] t208343 = true := by
  decide +kernel
def t208342 : CertTree := (.branch false t220597 [(2,t220598),(6,t220599)])
theorem t208342_ok : checkTreeNode 11 72 14 [1,6,0,2,8,3,0,12,5,4] [] [] t208342 = true := by
  dsimp only [t208342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220597_ok,t220598_ok,t220599_ok]
  decide +kernel
def t208341 : CertTree := (.branch false t220594 [(2,t220595),(7,t220596)])
theorem t208341_ok : checkTreeNode 11 72 14 [1,6,0,2,8,3,12,0,5,4] [] [] t208341 = true := by
  dsimp only [t208341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220594_ok,t220595_ok,t220596_ok]
  decide +kernel
def t185273 : CertTree := (.conflictDup 4 6 7 9)
theorem t185273_ok : checkTreeNode 11 72 13 [1,8,0,2,5,12,3,11,6,4] [] [] t185273 = true := by
  decide +kernel
def t185272 : CertTree := (.conflictDup 0 3 7 10)
theorem t185272_ok : checkTreeNode 11 72 13 [1,8,12,2,5,0,3,11,6,4] [] [] t185272 = true := by
  decide +kernel
def t185271 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185271_ok : checkTreeNode 11 72 13 [1,8,0,2,5,0,3,11,6,4] [12] [] t185271 = true := by
  decide +kernel
def t185270 : CertTree := (.conflictDup 3 6 7 9)
theorem t185270_ok : checkTreeNode 11 72 13 [1,8,0,2,5,11,3,12,6,4] [] [] t185270 = true := by
  decide +kernel
def t185269 : CertTree := (.conflictDup 2 4 5 7)
theorem t185269_ok : checkTreeNode 11 72 13 [1,8,12,2,5,11,3,0,6,4] [] [] t185269 = true := by
  decide +kernel
def t185268 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185268_ok : checkTreeNode 11 72 13 [1,8,0,2,5,11,3,0,6,4] [12] [] t185268 = true := by
  decide +kernel
def t185267 : CertTree := (.branch false t208393 [(2,t208394),(5,t208395)])
theorem t185267_ok : checkTreeNode 11 72 13 [1,10,0,2,5,0,3,6,8,4] [] [] t185267 = true := by
  dsimp only [t185267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208393_ok,t208394_ok,t208395_ok]
  decide +kernel
def t185266 : CertTree := (.branch false t208390 [(4,t208391),(7,t208392)])
theorem t185266_ok : checkTreeNode 11 72 13 [1,10,5,2,0,6,3,0,8,4] [] [] t185266 = true := by
  dsimp only [t185266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208390_ok,t208391_ok,t208392_ok]
  decide +kernel
def t185265 : CertTree := (.branch false t208387 [(2,t208388),(5,t208389)])
theorem t185265_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,3,9,7,4] [] [] t185265 = true := by
  dsimp only [t185265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208387_ok,t208388_ok,t208389_ok]
  decide +kernel
def t185264 : CertTree := (.branch false t208384 [(2,t208385),(7,t208386)])
theorem t185264_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,3,0,7,4] [] [] t185264 = true := by
  dsimp only [t185264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208384_ok,t208385_ok,t208386_ok]
  decide +kernel
def t185263 : CertTree := (.branch false t208381 [(2,t208382),(5,t208383)])
theorem t185263_ok : checkTreeNode 11 72 13 [1,5,0,2,9,0,3,7,8,4] [] [] t185263 = true := by
  dsimp only [t185263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208381_ok,t208382_ok,t208383_ok]
  decide +kernel
def t185262 : CertTree := (.conflictDup 4 6 7 10)
theorem t185262_ok : checkTreeNode 11 72 13 [1,5,0,2,12,8,3,7,9,4] [] [] t185262 = true := by
  decide +kernel
def t185261 : CertTree := (.conflictDup 0 4 7 10)
theorem t185261_ok : checkTreeNode 11 72 13 [1,5,12,2,0,8,3,7,9,4] [] [] t185261 = true := by
  decide +kernel
def t185260 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185260_ok : checkTreeNode 11 72 13 [1,5,0,2,0,8,3,7,9,4] [12] [] t185260 = true := by
  decide +kernel
def t185259 : CertTree := (.branch false t208378 [(2,t208379),(7,t208380)])
theorem t185259_ok : checkTreeNode 11 72 13 [1,5,0,2,9,7,3,0,8,4] [] [] t185259 = true := by
  dsimp only [t185259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208378_ok,t208379_ok,t208380_ok]
  decide +kernel
def t185258 : CertTree := (.conflictDup 3 6 7 10)
theorem t185258_ok : checkTreeNode 11 72 13 [1,5,0,2,12,7,3,8,9,4] [] [] t185258 = true := by
  decide +kernel
def t185257 : CertTree := (.conflictDup 1 3 7 9)
theorem t185257_ok : checkTreeNode 11 72 13 [1,5,12,2,0,7,3,8,9,4] [] [] t185257 = true := by
  decide +kernel
def t185256 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185256_ok : checkTreeNode 11 72 13 [1,5,0,2,0,7,3,8,9,4] [12] [] t185256 = true := by
  decide +kernel
def t185255 : CertTree := (.conflictDup 4 7 7 10)
theorem t185255_ok : checkTreeNode 11 72 13 [1,5,0,2,7,12,3,8,10,4] [] [] t185255 = true := by
  decide +kernel
def t185254 : CertTree := (.conflictDup 2 4 8 10)
theorem t185254_ok : checkTreeNode 11 72 13 [1,5,12,2,7,0,3,8,10,4] [] [] t185254 = true := by
  decide +kernel
def t185253 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185253_ok : checkTreeNode 11 72 13 [1,5,0,2,7,0,3,8,10,4] [12] [] t185253 = true := by
  decide +kernel
def t185252 : CertTree := (.conflictDup 4 6 6 8)
theorem t185252_ok : checkTreeNode 11 72 13 [1,5,0,2,7,8,3,12,10,4] [] [] t185252 = true := by
  decide +kernel
def t185251 : CertTree := (.conflictDup 2 4 8 10)
theorem t185251_ok : checkTreeNode 11 72 13 [1,5,12,2,7,8,3,0,10,4] [] [] t185251 = true := by
  decide +kernel
def t185250 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185250_ok : checkTreeNode 11 72 13 [1,5,0,2,7,8,3,0,10,4] [12] [] t185250 = true := by
  decide +kernel
def t185222 : CertTree := (.conflictDup 4 6 7 10)
theorem t185222_ok : checkTreeNode 11 72 13 [1,7,0,2,12,3,10,6,5,4] [] [] t185222 = true := by
  decide +kernel
def t185221 : CertTree := (.conflictDup 1 4 6 9)
theorem t185221_ok : checkTreeNode 11 72 13 [1,7,12,2,0,3,10,6,5,4] [] [] t185221 = true := by
  decide +kernel
def t185220 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185220_ok : checkTreeNode 11 72 13 [1,7,0,2,0,3,10,6,5,4] [12] [] t185220 = true := by
  decide +kernel
def t185219 : CertTree := (.branch false t208350 [(4,t208351),(6,t208352)])
theorem t185219_ok : checkTreeNode 11 72 13 [1,7,10,2,0,3,0,6,5,4] [] [] t185219 = true := by
  dsimp only [t185219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208350_ok,t208351_ok,t208352_ok]
  decide +kernel
def t185218 : CertTree := (.conflictDup 2 5 7 10)
theorem t185218_ok : checkTreeNode 11 72 13 [1,0,6,2,12,3,7,11,5,4] [] [] t185218 = true := by
  decide +kernel
def t185217 : CertTree := (.conflictDup 1 4 7 10)
theorem t185217_ok : checkTreeNode 11 72 13 [1,12,6,2,0,3,7,11,5,4] [] [] t185217 = true := by
  decide +kernel
def t185216 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t185216_ok : checkTreeNode 11 72 13 [1,0,6,2,0,3,7,11,5,4] [12] [] t185216 = true := by
  decide +kernel
def t185215 : CertTree := (.branch false t208347 [(4,t208348),(7,t208349)])
theorem t185215_ok : checkTreeNode 11 72 13 [1,11,6,2,0,3,7,0,5,4] [] [] t185215 = true := by
  dsimp only [t185215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208347_ok,t208348_ok,t208349_ok]
  decide +kernel
def t185214 : CertTree := (.conflictDup 4 6 7 9)
theorem t185214_ok : checkTreeNode 11 72 13 [1,6,0,2,12,3,8,10,5,4] [] [] t185214 = true := by
  decide +kernel
def t185213 : CertTree := (.conflictDup 0 3 7 10)
theorem t185213_ok : checkTreeNode 11 72 13 [1,6,12,2,0,3,8,10,5,4] [] [] t185213 = true := by
  decide +kernel
def t185212 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t185212_ok : checkTreeNode 11 72 13 [1,6,0,2,0,3,8,10,5,4] [12] [] t185212 = true := by
  decide +kernel
def t185211 : CertTree := (.advance 4 6 t208346)
theorem t185211_ok : checkTreeNode 11 72 13 [1,6,0,2,10,3,8,0,5,4] [] [] t185211 = true := by
  dsimp only [t185211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208346_ok]
  decide +kernel
def t185210 : CertTree := (.branch false t208343 [(4,t208344),(7,t208345)])
theorem t185210_ok : checkTreeNode 11 72 13 [1,6,10,2,0,3,8,0,5,4] [] [] t185210 = true := by
  dsimp only [t185210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208343_ok,t208344_ok,t208345_ok]
  decide +kernel
def t185209 : CertTree := (.advance 3 6 t208342)
theorem t185209_ok : checkTreeNode 11 72 13 [1,6,0,2,8,3,0,12,5,4] [] [] t185209 = true := by
  dsimp only [t185209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208342_ok]
  decide +kernel
def t185208 : CertTree := (.advance 3 6 t208341)
theorem t185208_ok : checkTreeNode 11 72 13 [1,6,0,2,8,3,12,0,5,4] [] [] t185208 = true := by
  dsimp only [t185208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208341_ok]
  decide +kernel
def t185207 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t185207_ok : checkTreeNode 11 72 13 [1,6,12,2,8,3,0,0,5,4] [] [] t185207 = true := by
  decide +kernel
def t185206 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t185206_ok : checkTreeNode 11 72 13 [1,6,0,2,8,3,0,0,5,4] [12] [] t185206 = true := by
  decide +kernel
def t153467 : CertTree := (.branch false t185271 [(2,t185272),(5,t185273)])
theorem t153467_ok : checkTreeNode 11 72 12 [1,8,0,2,5,0,3,11,6,4] [] [] t153467 = true := by
  dsimp only [t153467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185271_ok,t185272_ok,t185273_ok]
  decide +kernel
def t153466 : CertTree := (.branch false t185268 [(2,t185269),(7,t185270)])
theorem t153466_ok : checkTreeNode 11 72 12 [1,8,0,2,5,11,3,0,6,4] [] [] t153466 = true := by
  dsimp only [t153466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185268_ok,t185269_ok,t185270_ok]
  decide +kernel
def t153465 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153465_ok : checkTreeNode 11 72 12 [1,8,11,2,5,0,3,0,6,4] [] [] t153465 = true := by
  decide +kernel
def t153464 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153464_ok : checkTreeNode 11 72 12 [1,8,0,2,5,0,3,0,6,4] [11] [] t153464 = true := by
  decide +kernel
def t153463 : CertTree := (.advance 8 10 t185267)
theorem t153463_ok : checkTreeNode 11 72 12 [1,10,0,2,5,0,3,6,8,4] [] [] t153463 = true := by
  dsimp only [t153463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185267_ok]
  decide +kernel
def t153462 : CertTree := (.advance 8 10 t185266)
theorem t153462_ok : checkTreeNode 11 72 12 [1,10,5,2,0,6,3,0,8,4] [] [] t153462 = true := by
  dsimp only [t153462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185266_ok]
  decide +kernel
def t153461 : CertTree := (.advance 6 8 t185265)
theorem t153461_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,3,9,7,4] [] [] t153461 = true := by
  dsimp only [t153461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185265_ok]
  decide +kernel
def t153460 : CertTree := (.advance 5 7 t185264)
theorem t153460_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,3,0,7,4] [] [] t153460 = true := by
  dsimp only [t153460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185264_ok]
  decide +kernel
def t153459 : CertTree := (.advance 8 10 t185263)
theorem t153459_ok : checkTreeNode 11 72 12 [1,5,0,2,9,0,3,7,8,4] [] [] t153459 = true := by
  dsimp only [t153459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185263_ok]
  decide +kernel
def t153458 : CertTree := (.branch false t185260 [(2,t185261),(4,t185262)])
theorem t153458_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,3,7,9,4] [] [] t153458 = true := by
  dsimp only [t153458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185260_ok,t185261_ok,t185262_ok]
  decide +kernel
def t153457 : CertTree := (.advance 8 10 t185259)
theorem t153457_ok : checkTreeNode 11 72 12 [1,5,0,2,9,7,3,0,8,4] [] [] t153457 = true := by
  dsimp only [t153457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185259_ok]
  decide +kernel
def t153456 : CertTree := (.branch false t185256 [(2,t185257),(4,t185258)])
theorem t153456_ok : checkTreeNode 11 72 12 [1,5,0,2,0,7,3,8,9,4] [] [] t153456 = true := by
  dsimp only [t153456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185256_ok,t185257_ok,t185258_ok]
  decide +kernel
def t153455 : CertTree := (.conflictDup 4 6 7 9)
theorem t153455_ok : checkTreeNode 11 72 12 [1,5,0,2,7,11,3,10,8,4] [] [] t153455 = true := by
  decide +kernel
def t153454 : CertTree := (.conflictDup 1 4 7 9)
theorem t153454_ok : checkTreeNode 11 72 12 [1,5,11,2,7,0,3,10,8,4] [] [] t153454 = true := by
  decide +kernel
def t153453 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153453_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,3,10,8,4] [11] [] t153453 = true := by
  decide +kernel
def t153452 : CertTree := (.conflictDup 3 6 7 9)
theorem t153452_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,3,11,8,4] [] [] t153452 = true := by
  decide +kernel
def t153451 : CertTree := (.conflictDup 2 4 5 7)
theorem t153451_ok : checkTreeNode 11 72 12 [1,5,11,2,7,10,3,0,8,4] [] [] t153451 = true := by
  decide +kernel
def t153450 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153450_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,3,0,8,4] [11] [] t153450 = true := by
  decide +kernel
def t153449 : CertTree := (.branch false t185253 [(2,t185254),(5,t185255)])
theorem t153449_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,3,8,10,4] [] [] t153449 = true := by
  dsimp only [t153449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185253_ok,t185254_ok,t185255_ok]
  decide +kernel
def t153448 : CertTree := (.branch false t185250 [(2,t185251),(7,t185252)])
theorem t153448_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,3,0,10,4] [] [] t153448 = true := by
  dsimp only [t153448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185250_ok,t185251_ok,t185252_ok]
  decide +kernel
def t153402 : CertTree := (.branch false t185220 [(2,t185221),(4,t185222)])
theorem t153402_ok : checkTreeNode 11 72 12 [1,7,0,2,0,3,10,6,5,4] [] [] t153402 = true := by
  dsimp only [t153402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185220_ok,t185221_ok,t185222_ok]
  decide +kernel
def t153401 : CertTree := (.advance 2 4 t185219)
theorem t153401_ok : checkTreeNode 11 72 12 [1,7,10,2,0,3,0,6,5,4] [] [] t153401 = true := by
  dsimp only [t153401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185219_ok]
  decide +kernel
def t153400 : CertTree := (.branch false t185216 [(1,t185217),(4,t185218)])
theorem t153400_ok : checkTreeNode 11 72 12 [1,0,6,2,0,3,7,11,5,4] [] [] t153400 = true := by
  dsimp only [t153400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185216_ok,t185217_ok,t185218_ok]
  decide +kernel
def t153399 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t153399_ok : checkTreeNode 11 72 12 [1,0,6,2,11,3,7,0,5,4] [] [] t153399 = true := by
  decide +kernel
def t153398 : CertTree := (.advance 0 2 t185215)
theorem t153398_ok : checkTreeNode 11 72 12 [1,11,6,2,0,3,7,0,5,4] [] [] t153398 = true := by
  dsimp only [t153398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185215_ok]
  decide +kernel
def t153397 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153397_ok : checkTreeNode 11 72 12 [1,0,6,2,0,3,7,0,5,4] [11] [] t153397 = true := by
  decide +kernel
def t153396 : CertTree := (.branch false t185212 [(2,t185213),(4,t185214)])
theorem t153396_ok : checkTreeNode 11 72 12 [1,6,0,2,0,3,8,10,5,4] [] [] t153396 = true := by
  dsimp only [t153396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185212_ok,t185213_ok,t185214_ok]
  decide +kernel
def t153395 : CertTree := (.advance 3 5 t185211)
theorem t153395_ok : checkTreeNode 11 72 12 [1,6,0,2,10,3,8,0,5,4] [] [] t153395 = true := by
  dsimp only [t153395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185211_ok]
  decide +kernel
def t153394 : CertTree := (.advance 2 4 t185210)
theorem t153394_ok : checkTreeNode 11 72 12 [1,6,10,2,0,3,8,0,5,4] [] [] t153394 = true := by
  dsimp only [t153394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185210_ok]
  decide +kernel
def t153393 : CertTree := (.branch false t185206 [(2,t185207),(6,t185208),(7,t185209)])
theorem t153393_ok : checkTreeNode 11 72 12 [1,6,0,2,8,3,0,0,5,4] [] [] t153393 = true := by
  dsimp only [t153393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185206_ok,t185207_ok,t185208_ok,t185209_ok]
  decide +kernel
def t153392 : CertTree := (.conflictDup 1 4 7 9)
theorem t153392_ok : checkTreeNode 11 72 12 [1,6,8,2,0,3,0,11,5,4] [] [] t153392 = true := by
  decide +kernel
def t153391 : CertTree := (.conflictDup 1 3 5 7)
theorem t153391_ok : checkTreeNode 11 72 12 [1,6,8,2,0,3,11,0,5,4] [] [] t153391 = true := by
  decide +kernel
def t153390 : CertTree := (.conflictDup 1 3 4 6)
theorem t153390_ok : checkTreeNode 11 72 12 [1,6,8,2,11,3,0,0,5,4] [] [] t153390 = true := by
  decide +kernel
def t153389 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t153389_ok : checkTreeNode 11 72 12 [1,6,8,2,0,3,0,0,5,4] [11] [] t153389 = true := by
  decide +kernel
def t115641 : CertTree := (.branch false t153464 [(2,t153465),(5,t153466),(7,t153467)])
theorem t115641_ok : checkTreeNode 11 72 11 [1,8,0,2,5,0,3,0,6,4] [] [] t115641 = true := by
  dsimp only [t115641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153464_ok,t153465_ok,t153466_ok,t153467_ok]
  decide +kernel
def t115640 : CertTree := (.conflictDup 4 7 7 10)
theorem t115640_ok : checkTreeNode 11 72 11 [1,0,0,2,5,10,3,6,8,4] [] [] t115640 = true := by
  decide +kernel
def t115639 : CertTree := (.conflictDup 2 4 8 10)
theorem t115639_ok : checkTreeNode 11 72 11 [1,0,10,2,5,0,3,6,8,4] [] [] t115639 = true := by
  decide +kernel
def t115638 : CertTree := (.advance 0 2 t153463)
theorem t115638_ok : checkTreeNode 11 72 11 [1,10,0,2,5,0,3,6,8,4] [] [] t115638 = true := by
  dsimp only [t115638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153463_ok]
  decide +kernel
def t115637 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t115637_ok : checkTreeNode 11 72 11 [1,0,0,2,5,0,3,6,8,4] [10] [] t115637 = true := by
  decide +kernel
def t115636 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t115636_ok : checkTreeNode 11 72 11 [1,0,5,2,0,6,3,10,8,4] [] [] t115636 = true := by
  decide +kernel
def t115635 : CertTree := (.conflictDup 3 5 8 10)
theorem t115635_ok : checkTreeNode 11 72 11 [1,0,5,2,10,6,3,0,8,4] [] [] t115635 = true := by
  decide +kernel
def t115634 : CertTree := (.advance 0 2 t153462)
theorem t115634_ok : checkTreeNode 11 72 11 [1,10,5,2,0,6,3,0,8,4] [] [] t115634 = true := by
  dsimp only [t115634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153462_ok]
  decide +kernel
def t115633 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t115633_ok : checkTreeNode 11 72 11 [1,0,5,2,0,6,3,0,8,4] [10] [] t115633 = true := by
  decide +kernel
def t115632 : CertTree := (.advance 8 10 t153461)
theorem t115632_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,3,9,7,4] [] [] t115632 = true := by
  dsimp only [t115632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153461_ok]
  decide +kernel
def t115631 : CertTree := (.advance 8 10 t153460)
theorem t115631_ok : checkTreeNode 11 72 11 [1,5,0,2,8,9,3,0,7,4] [] [] t115631 = true := by
  dsimp only [t115631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153460_ok]
  decide +kernel
def t115630 : CertTree := (.advance 3 5 t153459)
theorem t115630_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,3,7,8,4] [] [] t115630 = true := by
  dsimp only [t115630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153459_ok]
  decide +kernel
def t115629 : CertTree := (.advance 5 7 t153458)
theorem t115629_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,3,7,9,4] [] [] t115629 = true := by
  dsimp only [t115629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153458_ok]
  decide +kernel
def t115628 : CertTree := (.advance 3 5 t153457)
theorem t115628_ok : checkTreeNode 11 72 11 [1,5,0,2,9,7,3,0,8,4] [] [] t115628 = true := by
  dsimp only [t115628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153457_ok]
  decide +kernel
def t115627 : CertTree := (.advance 6 8 t153456)
theorem t115627_ok : checkTreeNode 11 72 11 [1,5,0,2,0,7,3,8,9,4] [] [] t115627 = true := by
  dsimp only [t115627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153456_ok]
  decide +kernel
def t115626 : CertTree := (.branch false t153453 [(2,t153454),(5,t153455)])
theorem t115626_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,3,10,8,4] [] [] t115626 = true := by
  dsimp only [t115626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153453_ok,t153454_ok,t153455_ok]
  decide +kernel
def t115625 : CertTree := (.branch false t153450 [(2,t153451),(7,t153452)])
theorem t115625_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,3,0,8,4] [] [] t115625 = true := by
  dsimp only [t115625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153450_ok,t153451_ok,t153452_ok]
  decide +kernel
def t115624 : CertTree := (.conflictDup 2 4 8 10)
theorem t115624_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,3,0,8,4] [] [] t115624 = true := by
  decide +kernel
def t115623 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115623_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,3,0,8,4] [10] [] t115623 = true := by
  decide +kernel
def t115622 : CertTree := (.advance 6 8 t153449)
theorem t115622_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,3,8,10,4] [] [] t115622 = true := by
  dsimp only [t115622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153449_ok]
  decide +kernel
def t115621 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t115621_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,3,8,0,4] [] [] t115621 = true := by
  decide +kernel
def t115620 : CertTree := (.dual 5 [(1,p 0x54a4a04a4e4463143188)] [])
theorem t115620_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,3,8,0,4] [] [] t115620 = true := by
  decide +kernel
def t115619 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115619_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,3,8,0,4] [10] [] t115619 = true := by
  decide +kernel
def t115618 : CertTree := (.advance 5 7 t153448)
theorem t115618_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,3,0,10,4] [] [] t115618 = true := by
  dsimp only [t115618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153448_ok]
  decide +kernel
def t115617 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t115617_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,3,10,0,4] [] [] t115617 = true := by
  decide +kernel
def t115616 : CertTree := (.conflictDup 0 4 4 7)
theorem t115616_ok : checkTreeNode 11 72 11 [1,5,10,2,7,8,3,0,0,4] [] [] t115616 = true := by
  decide +kernel
def t115615 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t115615_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,3,0,0,4] [10] [] t115615 = true := by
  decide +kernel
def t115570 : CertTree := (.advance 7 9 t153402)
theorem t115570_ok : checkTreeNode 11 72 11 [1,7,0,2,0,3,10,6,5,4] [] [] t115570 = true := by
  dsimp only [t115570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153402_ok]
  decide +kernel
def t115569 : CertTree := (.conflictDup 3 6 7 10)
theorem t115569_ok : checkTreeNode 11 72 11 [1,7,0,2,10,3,0,6,5,4] [] [] t115569 = true := by
  decide +kernel
def t115568 : CertTree := (.advance 7 9 t153401)
theorem t115568_ok : checkTreeNode 11 72 11 [1,7,10,2,0,3,0,6,5,4] [] [] t115568 = true := by
  dsimp only [t115568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153401_ok]
  decide +kernel
def t115567 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t115567_ok : checkTreeNode 11 72 11 [1,7,0,2,0,3,0,6,5,4] [10] [] t115567 = true := by
  decide +kernel
def t115566 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t115566_ok : checkTreeNode 11 72 11 [1,0,6,2,0,3,10,7,5,4] [] [] t115566 = true := by
  decide +kernel
def t115565 : CertTree := (.conflictDup 3 5 7 9)
theorem t115565_ok : checkTreeNode 11 72 11 [1,0,6,2,10,3,0,7,5,4] [] [] t115565 = true := by
  decide +kernel
def t115564 : CertTree := (.conflictDup 1 3 7 10)
theorem t115564_ok : checkTreeNode 11 72 11 [1,10,6,2,0,3,0,7,5,4] [] [] t115564 = true := by
  decide +kernel
def t115563 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t115563_ok : checkTreeNode 11 72 11 [1,0,6,2,0,3,0,7,5,4] [10] [] t115563 = true := by
  decide +kernel
def t115562 : CertTree := (.branch false t153397 [(1,t153398),(4,t153399),(7,t153400)])
theorem t115562_ok : checkTreeNode 11 72 11 [1,0,6,2,0,3,7,0,5,4] [] [] t115562 = true := by
  dsimp only [t115562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153397_ok,t153398_ok,t153399_ok,t153400_ok]
  decide +kernel
def t115561 : CertTree := (.conflictDup 5 7 7 9)
theorem t115561_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,10,8,5,4] [] [] t115561 = true := by
  decide +kernel
def t115560 : CertTree := (.conflictDup 4 6 7 9)
theorem t115560_ok : checkTreeNode 11 72 11 [1,6,0,2,10,3,0,8,5,4] [] [] t115560 = true := by
  decide +kernel
def t115559 : CertTree := (.conflictDup 0 3 7 10)
theorem t115559_ok : checkTreeNode 11 72 11 [1,6,10,2,0,3,0,8,5,4] [] [] t115559 = true := by
  decide +kernel
def t115558 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t115558_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,0,8,5,4] [10] [] t115558 = true := by
  decide +kernel
def t115557 : CertTree := (.advance 5 7 t153396)
theorem t115557_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,8,10,5,4] [] [] t115557 = true := by
  dsimp only [t115557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153396_ok]
  decide +kernel
def t115556 : CertTree := (.advance 5 7 t153395)
theorem t115556_ok : checkTreeNode 11 72 11 [1,6,0,2,10,3,8,0,5,4] [] [] t115556 = true := by
  dsimp only [t115556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153395_ok]
  decide +kernel
def t115555 : CertTree := (.advance 5 7 t153394)
theorem t115555_ok : checkTreeNode 11 72 11 [1,6,10,2,0,3,8,0,5,4] [] [] t115555 = true := by
  dsimp only [t115555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153394_ok]
  decide +kernel
def t115554 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t115554_ok : checkTreeNode 11 72 11 [1,6,0,2,0,3,8,0,5,4] [10] [] t115554 = true := by
  decide +kernel
def t115553 : CertTree := (.advance 4 6 t153393)
theorem t115553_ok : checkTreeNode 11 72 11 [1,6,0,2,8,3,0,0,5,4] [] [] t115553 = true := by
  dsimp only [t115553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153393_ok]
  decide +kernel
def t115552 : CertTree := (.branch false t153389 [(4,t153390),(6,t153391),(7,t153392)])
theorem t115552_ok : checkTreeNode 11 72 11 [1,6,8,2,0,3,0,0,5,4] [] [] t115552 = true := by
  dsimp only [t115552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153389_ok,t153390_ok,t153391_ok,t153392_ok]
  decide +kernel
def t77178 : CertTree := (.conflictDup 4 6 7 9)
theorem t77178_ok : checkTreeNode 11 72 10 [1,0,0,2,5,9,3,8,6,4] [] [] t77178 = true := by
  decide +kernel
def t77177 : CertTree := (.conflictDup 2 4 6 8)
theorem t77177_ok : checkTreeNode 11 72 10 [1,0,9,2,5,0,3,8,6,4] [] [] t77177 = true := by
  decide +kernel
def t77176 : CertTree := (.conflictDup 0 2 8 10)
theorem t77176_ok : checkTreeNode 11 72 10 [1,9,0,2,5,0,3,8,6,4] [] [] t77176 = true := by
  decide +kernel
def t77175 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77175_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,3,8,6,4] [9] [] t77175 = true := by
  decide +kernel
def t77174 : CertTree := (.advance 8 10 t115641)
theorem t77174_ok : checkTreeNode 11 72 10 [1,8,0,2,5,0,3,0,6,4] [] [] t77174 = true := by
  dsimp only [t77174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115641_ok]
  decide +kernel
def t77173 : CertTree := (.branch false t115637 [(1,t115638),(2,t115639),(5,t115640)])
theorem t77173_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,3,6,8,4] [] [] t77173 = true := by
  dsimp only [t77173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115637_ok,t115638_ok,t115639_ok,t115640_ok]
  decide +kernel
def t77172 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t77172_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,3,9,6,4] [] [] t77172 = true := by
  decide +kernel
def t77171 : CertTree := (.conflictDup 3 5 5 7)
theorem t77171_ok : checkTreeNode 11 72 10 [1,0,5,2,9,8,3,0,6,4] [] [] t77171 = true := by
  decide +kernel
def t77170 : CertTree := (.conflictDup 0 2 8 10)
theorem t77170_ok : checkTreeNode 11 72 10 [1,9,5,2,0,8,3,0,6,4] [] [] t77170 = true := by
  decide +kernel
def t77169 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77169_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,3,0,6,4] [9] [] t77169 = true := by
  decide +kernel
def t77168 : CertTree := (.branch false t115633 [(1,t115634),(4,t115635),(7,t115636)])
theorem t77168_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,3,0,8,4] [] [] t77168 = true := by
  dsimp only [t77168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115633_ok,t115634_ok,t115635_ok,t115636_ok]
  decide +kernel
def t77167 : CertTree := (.advance 3 5 t115632)
theorem t77167_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,3,9,7,4] [] [] t77167 = true := by
  dsimp only [t77167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115632_ok]
  decide +kernel
def t77166 : CertTree := (.advance 3 5 t115631)
theorem t77166_ok : checkTreeNode 11 72 10 [1,5,0,2,8,9,3,0,7,4] [] [] t77166 = true := by
  dsimp only [t77166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115631_ok]
  decide +kernel
def t77165 : CertTree := (.conflictDup 2 4 8 10)
theorem t77165_ok : checkTreeNode 11 72 10 [1,5,9,2,8,0,3,0,7,4] [] [] t77165 = true := by
  decide +kernel
def t77164 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t77164_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,3,0,7,4] [9] [] t77164 = true := by
  decide +kernel
def t77163 : CertTree := (.conflictDup 5 7 8 10)
theorem t77163_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,3,7,8,4] [] [] t77163 = true := by
  decide +kernel
def t77162 : CertTree := (.advance 6 8 t115630)
theorem t77162_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,3,7,8,4] [] [] t77162 = true := by
  dsimp only [t77162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115630_ok]
  decide +kernel
def t77161 : CertTree := (.conflictDup 0 3 7 9)
theorem t77161_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,3,7,8,4] [] [] t77161 = true := by
  decide +kernel
def t77160 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77160_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,3,7,8,4] [9] [] t77160 = true := by
  decide +kernel
def t77159 : CertTree := (.advance 6 8 t115629)
theorem t77159_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,3,7,9,4] [] [] t77159 = true := by
  dsimp only [t77159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115629_ok]
  decide +kernel
def t77158 : CertTree := (.conflictDup 3 5 5 7)
theorem t77158_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,3,7,0,4] [] [] t77158 = true := by
  decide +kernel
def t77157 : CertTree := (.conflictDup 2 4 5 7)
theorem t77157_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,3,7,0,4] [] [] t77157 = true := by
  decide +kernel
def t77156 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77156_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,3,7,0,4] [9] [] t77156 = true := by
  decide +kernel
def t77155 : CertTree := (.conflictDup 6 8 8 10)
theorem t77155_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,3,9,8,4] [] [] t77155 = true := by
  decide +kernel
def t77154 : CertTree := (.advance 5 7 t115628)
theorem t77154_ok : checkTreeNode 11 72 10 [1,5,0,2,9,7,3,0,8,4] [] [] t77154 = true := by
  dsimp only [t77154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115628_ok]
  decide +kernel
def t77153 : CertTree := (.dual 2 [(1,p 0x112107162948)] [])
theorem t77153_ok : checkTreeNode 11 72 10 [1,5,9,2,0,7,3,0,8,4] [] [] t77153 = true := by
  decide +kernel
def t77152 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t77152_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,3,0,8,4] [9] [] t77152 = true := by
  decide +kernel
def t77151 : CertTree := (.advance 5 7 t115627)
theorem t77151_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,3,8,9,4] [] [] t77151 = true := by
  dsimp only [t77151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115627_ok]
  decide +kernel
def t77150 : CertTree := (.conflictDup 3 5 6 8)
theorem t77150_ok : checkTreeNode 11 72 10 [1,5,0,2,9,7,3,8,0,4] [] [] t77150 = true := by
  decide +kernel
def t77149 : CertTree := (.conflictDup 2 4 6 8)
theorem t77149_ok : checkTreeNode 11 72 10 [1,5,9,2,0,7,3,8,0,4] [] [] t77149 = true := by
  decide +kernel
def t77148 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77148_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,3,8,0,4] [9] [] t77148 = true := by
  decide +kernel
def t77147 : CertTree := (.branch false t115623 [(2,t115624),(5,t115625),(7,t115626)])
theorem t77147_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,3,0,8,4] [] [] t77147 = true := by
  dsimp only [t77147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115623_ok,t115624_ok,t115625_ok,t115626_ok]
  decide +kernel
def t77146 : CertTree := (.branch false t115619 [(2,t115620),(5,t115621),(8,t115622)])
theorem t77146_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,3,8,0,4] [] [] t77146 = true := by
  dsimp only [t77146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115619_ok,t115620_ok,t115621_ok,t115622_ok]
  decide +kernel
def t77145 : CertTree := (.branch false t115615 [(2,t115616),(7,t115617),(8,t115618)])
theorem t77145_ok : checkTreeNode 11 72 10 [1,5,0,2,7,8,3,0,0,4] [] [] t77145 = true := by
  dsimp only [t77145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115615_ok,t115616_ok,t115617_ok,t115618_ok]
  decide +kernel
def t77077 : CertTree := (.branch false t115567 [(2,t115568),(4,t115569),(6,t115570)])
theorem t77077_ok : checkTreeNode 11 72 10 [1,7,0,2,0,3,0,6,5,4] [] [] t77077 = true := by
  dsimp only [t77077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115567_ok,t115568_ok,t115569_ok,t115570_ok]
  decide +kernel
def t77076 : CertTree := (.branch false t115563 [(1,t115564),(4,t115565),(6,t115566)])
theorem t77076_ok : checkTreeNode 11 72 10 [1,0,6,2,0,3,0,7,5,4] [] [] t77076 = true := by
  dsimp only [t77076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115563_ok,t115564_ok,t115565_ok,t115566_ok]
  decide +kernel
def t77075 : CertTree := (.advance 5 7 t115562)
theorem t77075_ok : checkTreeNode 11 72 10 [1,0,6,2,0,3,7,0,5,4] [] [] t77075 = true := by
  dsimp only [t77075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115562_ok]
  decide +kernel
def t77074 : CertTree := (.branch false t115558 [(2,t115559),(4,t115560),(6,t115561)])
theorem t77074_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,0,8,5,4] [] [] t77074 = true := by
  dsimp only [t77074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115558_ok,t115559_ok,t115560_ok,t115561_ok]
  decide +kernel
def t77073 : CertTree := (.branch false t115554 [(2,t115555),(4,t115556),(7,t115557)])
theorem t77073_ok : checkTreeNode 11 72 10 [1,6,0,2,0,3,8,0,5,4] [] [] t77073 = true := by
  dsimp only [t77073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115554_ok,t115555_ok,t115556_ok,t115557_ok]
  decide +kernel
def t77072 : CertTree := (.advance 3 5 t115553)
theorem t77072_ok : checkTreeNode 11 72 10 [1,6,0,2,8,3,0,0,5,4] [] [] t77072 = true := by
  dsimp only [t77072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115553_ok]
  decide +kernel
def t77071 : CertTree := (.advance 2 4 t115552)
theorem t77071_ok : checkTreeNode 11 72 10 [1,6,8,2,0,3,0,0,5,4] [] [] t77071 = true := by
  dsimp only [t77071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115552_ok]
  decide +kernel
def t44080 : CertTree := (.branch false t77175 [(1,t77176),(2,t77177),(5,t77178)])
theorem t44080_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,3,8,6,4] [] [] t44080 = true := by
  dsimp only [t44080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77175_ok,t77176_ok,t77177_ok,t77178_ok]
  decide +kernel
def t44079 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t44079_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,3,0,6,4] [] [] t44079 = true := by
  decide +kernel
def t44078 : CertTree := (.conflictDup 2 4 8 10)
theorem t44078_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,3,0,6,4] [] [] t44078 = true := by
  decide +kernel
def t44077 : CertTree := (.advance 0 2 t77174)
theorem t44077_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,3,0,6,4] [] [] t44077 = true := by
  dsimp only [t44077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77174_ok]
  decide +kernel
def t44076 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t44076_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,3,0,6,4] [8] [] t44076 = true := by
  decide +kernel
def t44075 : CertTree := (.advance 6 8 t77173)
theorem t44075_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,3,6,8,4] [] [] t44075 = true := by
  dsimp only [t44075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77173_ok]
  decide +kernel
def t44074 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t44074_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,3,6,0,4] [] [] t44074 = true := by
  decide +kernel
def t44073 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418818c3162882),(4,p 0x4a52)] [])
theorem t44073_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,3,6,0,4] [] [] t44073 = true := by
  decide +kernel
def t44072 : CertTree := (.conflictDup 0 2 6 8)
theorem t44072_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,3,6,0,4] [] [] t44072 = true := by
  decide +kernel
def t44071 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t44071_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,3,6,0,4] [8] [] t44071 = true := by
  decide +kernel
def t44070 : CertTree := (.dual 6 [(1,p 0x89e314814a3122082)] [])
theorem t44070_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,3,8,6,4] [] [] t44070 = true := by
  decide +kernel
def t44069 : CertTree := (.branch false t77169 [(1,t77170),(4,t77171),(7,t77172)])
theorem t44069_ok : checkTreeNode 11 72 9 [1,0,5,2,0,8,3,0,6,4] [] [] t44069 = true := by
  dsimp only [t44069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77169_ok,t77170_ok,t77171_ok,t77172_ok]
  decide +kernel
def t44068 : CertTree := (.conflictDup 3 5 8 10)
theorem t44068_ok : checkTreeNode 11 72 9 [1,0,5,2,8,0,3,0,6,4] [] [] t44068 = true := by
  decide +kernel
def t44067 : CertTree := (.dual 10001 [(1667,p 0x4c941c7962948),(3333,p 0x84207962948)] [])
theorem t44067_ok : checkTreeNode 11 72 9 [1,8,5,2,0,0,3,0,6,4] [] [] t44067 = true := by
  decide +kernel
def t44066 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t44066_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,3,0,6,4] [8] [] t44066 = true := by
  decide +kernel
def t44065 : CertTree := (.advance 5 7 t77168)
theorem t44065_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,3,0,8,4] [] [] t44065 = true := by
  dsimp only [t44065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77168_ok]
  decide +kernel
def t44064 : CertTree := (.dual 6 [(1,p 0x2a525029271e314814a3122082)] [])
theorem t44064_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,3,8,0,4] [] [] t44064 = true := by
  decide +kernel
def t44063 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t44063_ok : checkTreeNode 11 72 9 [1,0,5,2,8,6,3,0,0,4] [] [] t44063 = true := by
  decide +kernel
def t44062 : CertTree := (.conflictDup 0 2 5 7)
theorem t44062_ok : checkTreeNode 11 72 9 [1,8,5,2,0,6,3,0,0,4] [] [] t44062 = true := by
  decide +kernel
def t44061 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t44061_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,3,0,0,4] [8] [] t44061 = true := by
  decide +kernel
def t44060 : CertTree := (.conflictDup 6 8 8 10)
theorem t44060_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,3,8,7,4] [] [] t44060 = true := by
  decide +kernel
def t44059 : CertTree := (.conflictDup 5 7 8 10)
theorem t44059_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,3,0,7,4] [] [] t44059 = true := by
  decide +kernel
def t44058 : CertTree := (.branch false t77164 [(2,t77165),(5,t77166),(7,t77167)])
theorem t44058_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,3,0,7,4] [] [] t44058 = true := by
  dsimp only [t44058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77164_ok,t77165_ok,t77166_ok,t77167_ok]
  decide +kernel
def t44057 : CertTree := (.dual 10001 [(1667,p 0x4c941c7962948),(3333,p 0x84207962948)] [])
theorem t44057_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,3,0,7,4] [] [] t44057 = true := by
  decide +kernel
def t44056 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t44056_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,3,0,7,4] [8] [] t44056 = true := by
  decide +kernel
def t44055 : CertTree := (.branch false t77160 [(2,t77161),(4,t77162),(5,t77163)])
theorem t44055_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,3,7,8,4] [] [] t44055 = true := by
  dsimp only [t44055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77160_ok,t77161_ok,t77162_ok,t77163_ok]
  decide +kernel
def t44054 : CertTree := (.branch false t77156 [(2,t77157),(4,t77158),(8,t77159)])
theorem t44054_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,3,7,0,4] [] [] t44054 = true := by
  dsimp only [t44054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77156_ok,t77157_ok,t77158_ok,t77159_ok]
  decide +kernel
def t44053 : CertTree := (.conflictDup 3 5 6 8)
theorem t44053_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,3,7,0,4] [] [] t44053 = true := by
  decide +kernel
def t44052 : CertTree := (.conflictDup 2 4 6 8)
theorem t44052_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,3,7,0,4] [] [] t44052 = true := by
  decide +kernel
def t44051 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t44051_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,3,7,0,4] [8] [] t44051 = true := by
  decide +kernel
def t44050 : CertTree := (.branch false t77152 [(2,t77153),(4,t77154),(7,t77155)])
theorem t44050_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,3,0,8,4] [] [] t44050 = true := by
  dsimp only [t44050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77152_ok,t77153_ok,t77154_ok,t77155_ok]
  decide +kernel
def t44049 : CertTree := (.branch false t77148 [(2,t77149),(4,t77150),(8,t77151)])
theorem t44049_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,3,8,0,4] [] [] t44049 = true := by
  dsimp only [t44049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77148_ok,t77149_ok,t77150_ok,t77151_ok]
  decide +kernel
def t44048 : CertTree := (.conflictDup 3 5 5 7)
theorem t44048_ok : checkTreeNode 11 72 9 [1,5,0,2,8,7,3,0,0,4] [] [] t44048 = true := by
  decide +kernel
def t44047 : CertTree := (.conflictDup 2 4 5 7)
theorem t44047_ok : checkTreeNode 11 72 9 [1,5,8,2,0,7,3,0,0,4] [] [] t44047 = true := by
  decide +kernel
def t44046 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t44046_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,3,0,0,4] [8] [] t44046 = true := by
  decide +kernel
def t44045 : CertTree := (.advance 3 5 t77147)
theorem t44045_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,3,0,8,4] [] [] t44045 = true := by
  dsimp only [t44045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77147_ok]
  decide +kernel
def t44044 : CertTree := (.advance 3 5 t77146)
theorem t44044_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,3,8,0,4] [] [] t44044 = true := by
  dsimp only [t44044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77146_ok]
  decide +kernel
def t44043 : CertTree := (.advance 3 5 t77145)
theorem t44043_ok : checkTreeNode 11 72 9 [1,5,0,2,7,8,3,0,0,4] [] [] t44043 = true := by
  dsimp only [t44043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77145_ok]
  decide +kernel
def t44042 : CertTree := (.dual 9 [(1,p 0xaaa4a0e4473143988),(2,p 0x4c8420318c)] [])
theorem t44042_ok : checkTreeNode 11 72 9 [1,5,8,2,7,0,3,0,0,4] [] [] t44042 = true := by
  decide +kernel
def t44041 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t44041_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,3,0,0,4] [8] [] t44041 = true := by
  decide +kernel
def t43959 : CertTree := (.advance 8 10 t77077)
theorem t43959_ok : checkTreeNode 11 72 9 [1,7,0,2,0,3,0,6,5,4] [] [] t43959 = true := by
  dsimp only [t43959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77077_ok]
  decide +kernel
def t43958 : CertTree := (.advance 8 10 t77076)
theorem t43958_ok : checkTreeNode 11 72 9 [1,0,6,2,0,3,0,7,5,4] [] [] t43958 = true := by
  dsimp only [t43958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77076_ok]
  decide +kernel
def t43957 : CertTree := (.advance 8 10 t77075)
theorem t43957_ok : checkTreeNode 11 72 9 [1,0,6,2,0,3,7,0,5,4] [] [] t43957 = true := by
  dsimp only [t43957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77075_ok]
  decide +kernel
def t43956 : CertTree := (.advance 8 10 t77074)
theorem t43956_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,8,5,4] [] [] t43956 = true := by
  dsimp only [t43956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77074_ok]
  decide +kernel
def t43955 : CertTree := (.advance 8 10 t77073)
theorem t43955_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,8,0,5,4] [] [] t43955 = true := by
  dsimp only [t43955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77073_ok]
  decide +kernel
def t43954 : CertTree := (.advance 8 10 t77072)
theorem t43954_ok : checkTreeNode 11 72 9 [1,6,0,2,8,3,0,0,5,4] [] [] t43954 = true := by
  dsimp only [t43954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77072_ok]
  decide +kernel
def t43953 : CertTree := (.advance 8 10 t77071)
theorem t43953_ok : checkTreeNode 11 72 9 [1,6,8,2,0,3,0,0,5,4] [] [] t43953 = true := by
  dsimp only [t43953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77071_ok]
  decide +kernel
def t43952 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t43952_ok : checkTreeNode 11 72 9 [1,6,0,2,0,3,0,0,5,4] [8] [] t43952 = true := by
  decide +kernel
def t21539 : CertTree := (.branch false t44076 [(1,t44077),(2,t44078),(5,t44079),(7,t44080)])
theorem t21539_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,3,0,6,4] [] [] t21539 = true := by
  dsimp only [t21539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44076_ok,t44077_ok,t44078_ok,t44079_ok,t44080_ok]
  decide +kernel
def t21538 : CertTree := (.branch false t44071 [(1,t44072),(2,t44073),(5,t44074),(8,t44075)])
theorem t21538_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,3,6,0,4] [] [] t21538 = true := by
  dsimp only [t21538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44071_ok,t44072_ok,t44073_ok,t44074_ok,t44075_ok]
  decide +kernel
def t21537 : CertTree := (.branch false t44066 [(1,t44067),(4,t44068),(5,t44069),(7,t44070)])
theorem t21537_ok : checkTreeNode 11 72 8 [1,0,5,2,0,0,3,0,6,4] [] [] t21537 = true := by
  dsimp only [t21537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44066_ok,t44067_ok,t44068_ok,t44069_ok,t44070_ok]
  decide +kernel
def t21536 : CertTree := (.branch false t44061 [(1,t44062),(4,t44063),(7,t44064),(8,t44065)])
theorem t21536_ok : checkTreeNode 11 72 8 [1,0,5,2,0,6,3,0,0,4] [] [] t21536 = true := by
  dsimp only [t21536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44061_ok,t44062_ok,t44063_ok,t44064_ok,t44065_ok]
  decide +kernel
def t21535 : CertTree := (.branch false t44056 [(2,t44057),(4,t44058),(5,t44059),(7,t44060)])
theorem t21535_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,3,0,7,4] [] [] t21535 = true := by
  dsimp only [t21535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44056_ok,t44057_ok,t44058_ok,t44059_ok,t44060_ok]
  decide +kernel
def t21534 : CertTree := (.branch false t44051 [(2,t44052),(4,t44053),(5,t44054),(8,t44055)])
theorem t21534_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,3,7,0,4] [] [] t21534 = true := by
  dsimp only [t21534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44051_ok,t44052_ok,t44053_ok,t44054_ok,t44055_ok]
  decide +kernel
def t21533 : CertTree := (.branch false t44046 [(2,t44047),(4,t44048),(7,t44049),(8,t44050)])
theorem t21533_ok : checkTreeNode 11 72 8 [1,5,0,2,0,7,3,0,0,4] [] [] t21533 = true := by
  dsimp only [t21533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44046_ok,t44047_ok,t44048_ok,t44049_ok,t44050_ok]
  decide +kernel
def t21532 : CertTree := (.branch false t44041 [(2,t44042),(5,t44043),(7,t44044),(8,t44045)])
theorem t21532_ok : checkTreeNode 11 72 8 [1,5,0,2,7,0,3,0,0,4] [] [] t21532 = true := by
  dsimp only [t21532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44041_ok,t44042_ok,t44043_ok,t44044_ok,t44045_ok]
  decide +kernel
def t21531 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21531_ok : checkTreeNode 11 72 8 [1,5,7,2,0,0,3,0,0,4] [] [] t21531 = true := by
  decide +kernel
def t21530 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t21530_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,3,0,0,4] [7] [] t21530 = true := by
  decide +kernel
def t21467 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t21467_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,7,6,5,4] [] [] t21467 = true := by
  decide +kernel
def t21466 : CertTree := (.conflictDup 3 5 8 10)
theorem t21466_ok : checkTreeNode 11 72 8 [1,0,0,2,7,3,0,6,5,4] [] [] t21466 = true := by
  decide +kernel
def t21465 : CertTree := (.conflictDup 2 4 8 10)
theorem t21465_ok : checkTreeNode 11 72 8 [1,0,7,2,0,3,0,6,5,4] [] [] t21465 = true := by
  decide +kernel
def t21464 : CertTree := (.advance 0 2 t43959)
theorem t21464_ok : checkTreeNode 11 72 8 [1,7,0,2,0,3,0,6,5,4] [] [] t21464 = true := by
  dsimp only [t21464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43959_ok]
  decide +kernel
def t21463 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t21463_ok : checkTreeNode 11 72 8 [1,0,0,2,0,3,0,6,5,4] [7] [] t21463 = true := by
  decide +kernel
def t21462 : CertTree := (.advance 2 4 t43958)
theorem t21462_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,0,7,5,4] [] [] t21462 = true := by
  dsimp only [t21462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43958_ok]
  decide +kernel
def t21461 : CertTree := (.advance 2 4 t43957)
theorem t21461_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,7,0,5,4] [] [] t21461 = true := by
  dsimp only [t21461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43957_ok]
  decide +kernel
def t21460 : CertTree := (.conflictDup 3 5 8 10)
theorem t21460_ok : checkTreeNode 11 72 8 [1,0,6,2,7,3,0,0,5,4] [] [] t21460 = true := by
  decide +kernel
def t21459 : CertTree := (.conflictDup 0 2 2 4)
theorem t21459_ok : checkTreeNode 11 72 8 [1,7,6,2,0,3,0,0,5,4] [] [] t21459 = true := by
  decide +kernel
def t21458 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t21458_ok : checkTreeNode 11 72 8 [1,0,6,2,0,3,0,0,5,4] [7] [] t21458 = true := by
  decide +kernel
def t21457 : CertTree := (.branch false t43952 [(2,t43953),(4,t43954),(6,t43955),(7,t43956)])
theorem t21457_ok : checkTreeNode 11 72 8 [1,6,0,2,0,3,0,0,5,4] [] [] t21457 = true := by
  dsimp only [t21457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43952_ok,t43953_ok,t43954_ok,t43955_ok,t43956_ok]
  decide +kernel
def t8053 : CertTree := (.advance 3 5 t21539)
theorem t8053_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,3,0,6,4] [] [] t8053 = true := by
  dsimp only [t8053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21539_ok]
  decide +kernel
def t8052 : CertTree := (.advance 3 5 t21538)
theorem t8052_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,3,6,0,4] [] [] t8052 = true := by
  dsimp only [t8052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21538_ok]
  decide +kernel
def t8051 : CertTree := (.dual 10001 [(171,p 0xaaa520e290614828a41079a3082),(641,p 0xaaa520e250610828841069a3082),(43,p 0x54a42048a1082),(897,p 0x1521080a1082)] [])
theorem t8051_ok : checkTreeNode 11 72 7 [1,0,0,2,5,6,3,0,0,4] [] [] t8051 = true := by
  decide +kernel
def t8050 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8050_ok : checkTreeNode 11 72 7 [1,0,6,2,5,0,3,0,0,4] [] [] t8050 = true := by
  decide +kernel
def t8049 : CertTree := (.conflictDup 0 2 3 5)
theorem t8049_ok : checkTreeNode 11 72 7 [1,6,0,2,5,0,3,0,0,4] [] [] t8049 = true := by
  decide +kernel
def t8048 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t8048_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,3,0,0,4] [6] [] t8048 = true := by
  decide +kernel
def t8047 : CertTree := (.advance 2 4 t21537)
theorem t8047_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,3,0,6,4] [] [] t8047 = true := by
  dsimp only [t8047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21537_ok]
  decide +kernel
def t8046 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t8046_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,3,6,0,4] [] [] t8046 = true := by
  decide +kernel
def t8045 : CertTree := (.advance 2 4 t21536)
theorem t8045_ok : checkTreeNode 11 72 7 [1,0,5,2,0,6,3,0,0,4] [] [] t8045 = true := by
  dsimp only [t8045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21536_ok]
  decide +kernel
def t8044 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8044_ok : checkTreeNode 11 72 7 [1,0,5,2,6,0,3,0,0,4] [] [] t8044 = true := by
  decide +kernel
def t8043 : CertTree := (.conflictDup 0 2 2 4)
theorem t8043_ok : checkTreeNode 11 72 7 [1,6,5,2,0,0,3,0,0,4] [] [] t8043 = true := by
  decide +kernel
def t8042 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t8042_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,3,0,0,4] [6] [] t8042 = true := by
  decide +kernel
def t8041 : CertTree := (.branch false t21530 [(2,t21531),(4,t21532),(5,t21533),(7,t21534),(8,t21535)])
theorem t8041_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,3,0,0,4] [] [] t8041 = true := by
  dsimp only [t8041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21530_ok,t21531_ok,t21532_ok,t21533_ok,t21534_ok,t21535_ok]
  decide +kernel
def t7988 : CertTree := (.branch false t21463 [(1,t21464),(2,t21465),(4,t21466),(6,t21467)])
theorem t7988_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,6,5,4] [] [] t7988 = true := by
  dsimp only [t7988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21463_ok,t21464_ok,t21465_ok,t21466_ok,t21467_ok]
  decide +kernel
def t7987 : CertTree := (.conflictDup 5 7 8 10)
theorem t7987_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,6,0,5,4] [] [] t7987 = true := by
  decide +kernel
def t7986 : CertTree := (.conflictDup 4 6 8 10)
theorem t7986_ok : checkTreeNode 11 72 7 [1,0,0,2,6,3,0,0,5,4] [] [] t7986 = true := by
  decide +kernel
def t7985 : CertTree := (.branch false t21458 [(1,t21459),(4,t21460),(6,t21461),(7,t21462)])
theorem t7985_ok : checkTreeNode 11 72 7 [1,0,6,2,0,3,0,0,5,4] [] [] t7985 = true := by
  dsimp only [t7985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21458_ok,t21459_ok,t21460_ok,t21461_ok,t21462_ok]
  decide +kernel
def t7984 : CertTree := (.advance 0 2 t21457)
theorem t7984_ok : checkTreeNode 11 72 7 [1,6,0,2,0,3,0,0,5,4] [] [] t7984 = true := by
  dsimp only [t7984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21457_ok]
  decide +kernel
def t7983 : CertTree := (.dual 20 [(1,p 0xaaa51cc4472906962882),(1,p 0xaaa41cc3c62905922082),(1,p 0xa9e39cc34529038e1882)] [])
theorem t7983_ok : checkTreeNode 11 72 7 [1,0,0,2,0,3,0,0,5,4] [6] [] t7983 = true := by
  decide +kernel
def t2343 : CertTree := (.branch false t8048 [(1,t8049),(2,t8050),(5,t8051),(7,t8052),(8,t8053)])
theorem t2343_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,3,0,0,4] [] [] t2343 = true := by
  dsimp only [t2343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8048_ok,t8049_ok,t8050_ok,t8051_ok,t8052_ok,t8053_ok]
  decide +kernel
def t2342 : CertTree := (.branch false t8042 [(1,t8043),(4,t8044),(5,t8045),(7,t8046),(8,t8047)])
theorem t2342_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,3,0,0,4] [] [] t2342 = true := by
  dsimp only [t2342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8042_ok,t8043_ok,t8044_ok,t8045_ok,t8046_ok,t8047_ok]
  decide +kernel
def t2341 : CertTree := (.advance 0 2 t8041)
theorem t2341_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,3,0,0,4] [] [] t2341 = true := by
  dsimp only [t2341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8041_ok]
  decide +kernel
def t2340 : CertTree := (.dual 30 [(1,p 0x2aa9483954472906962882),(2,p 0x2aa9483913c62905922082),(2,p 0xa94840f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t2340_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,0,0,4] [5] [] t2340 = true := by
  decide +kernel
def t2303 : CertTree := (.branch false t7983 [(1,t7984),(2,t7985),(4,t7986),(6,t7987),(7,t7988)])
theorem t2303_ok : checkTreeNode 11 72 6 [1,0,0,2,0,3,0,0,5,4] [] [] t2303 = true := by
  dsimp only [t2303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7983_ok,t7984_ok,t7985_ok,t7986_ok,t7987_ok,t7988_ok]
  decide +kernel
end Pure11L72
