import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226749 : CertTree := (.conflictDup 2 4 7 9)
theorem t226749_ok : checkTreeNode 11 72 16 [1,3,15,5,6,8,10,13,7,2] [12] [] t226749 = true := by
  decide +kernel
def t226748 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226748_ok : checkTreeNode 11 72 16 [1,3,0,5,6,8,10,13,7,2] [15,12] [] t226748 = true := by
  decide +kernel
def t226747 : CertTree := (.conflictDup 0 3 7 10)
theorem t226747_ok : checkTreeNode 11 72 16 [1,3,15,5,6,7,14,9,8,2] [12] [] t226747 = true := by
  decide +kernel
def t226746 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226746_ok : checkTreeNode 11 72 16 [1,3,0,5,6,7,14,9,8,2] [15,12] [] t226746 = true := by
  decide +kernel
def t222388 : CertTree := (.conflictDup 1 3 7 10)
theorem t222388_ok : checkTreeNode 11 72 15 [1,3,14,5,6,13,10,8,7,2] [12] [] t222388 = true := by
  decide +kernel
def t222387 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222387_ok : checkTreeNode 11 72 15 [1,3,0,5,6,13,10,8,7,2] [14,12] [] t222387 = true := by
  decide +kernel
def t222386 : CertTree := (.conflictDup 1 3 7 10)
theorem t222386_ok : checkTreeNode 11 72 15 [1,3,14,5,6,10,12,8,7,2] [13] [] t222386 = true := by
  decide +kernel
def t222385 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222385_ok : checkTreeNode 11 72 15 [1,3,0,5,6,10,12,8,7,2] [14,13] [] t222385 = true := by
  decide +kernel
def t222384 : CertTree := (.branch false t226748 [(2,t226749)])
theorem t222384_ok : checkTreeNode 11 72 15 [1,3,0,5,6,8,10,13,7,2] [12] [] t222384 = true := by
  dsimp only [t222384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226748_ok,t226749_ok]
  decide +kernel
def t222383 : CertTree := (.conflictDup 1 3 7 10)
theorem t222383_ok : checkTreeNode 11 72 15 [1,3,14,5,6,12,9,7,8,2] [13] [] t222383 = true := by
  decide +kernel
def t222382 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222382_ok : checkTreeNode 11 72 15 [1,3,0,5,6,12,9,7,8,2] [14,13] [] t222382 = true := by
  decide +kernel
def t222381 : CertTree := (.branch false t226746 [(2,t226747)])
theorem t222381_ok : checkTreeNode 11 72 15 [1,3,0,5,6,7,14,9,8,2] [12] [] t222381 = true := by
  dsimp only [t222381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226746_ok,t226747_ok]
  decide +kernel
def t222380 : CertTree := (.conflictDup 2 4 7 10)
theorem t222380_ok : checkTreeNode 11 72 15 [1,3,14,5,6,7,0,9,8,2] [12] [] t222380 = true := by
  decide +kernel
def t222379 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222379_ok : checkTreeNode 11 72 15 [1,3,0,5,6,7,0,9,8,2] [14,12] [] t222379 = true := by
  decide +kernel
def t222378 : CertTree := (.conflictDup 4 7 7 9)
theorem t222378_ok : checkTreeNode 11 72 15 [1,3,0,5,6,7,9,14,8,2] [12] [] t222378 = true := by
  decide +kernel
def t222377 : CertTree := (.conflictDup 1 4 4 7)
theorem t222377_ok : checkTreeNode 11 72 15 [1,3,14,5,6,7,9,0,8,2] [12] [] t222377 = true := by
  decide +kernel
def t222376 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222376_ok : checkTreeNode 11 72 15 [1,3,0,5,6,7,9,0,8,2] [14,12] [] t222376 = true := by
  decide +kernel
def t212231 : CertTree := (.branch false t222387 [(2,t222388)])
theorem t212231_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,10,8,7,2] [12] [] t212231 = true := by
  dsimp only [t212231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222387_ok,t222388_ok]
  decide +kernel
def t212230 : CertTree := (.conflictDup 0 3 7 10)
theorem t212230_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,10,8,7,2] [12] [] t212230 = true := by
  decide +kernel
def t212229 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212229_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,10,8,7,2] [13,12] [] t212229 = true := by
  decide +kernel
def t212228 : CertTree := (.conflictDup 0 3 7 10)
theorem t212228_ok : checkTreeNode 11 72 14 [1,3,13,5,6,10,12,8,7,2] [] [] t212228 = true := by
  decide +kernel
def t212227 : CertTree := (.branch false t222385 [(2,t222386)])
theorem t212227_ok : checkTreeNode 11 72 14 [1,3,0,5,6,10,12,8,7,2] [13] [] t212227 = true := by
  dsimp only [t212227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222385_ok,t222386_ok]
  decide +kernel
def t212226 : CertTree := (.conflictDup 3 6 6 8)
theorem t212226_ok : checkTreeNode 11 72 14 [1,3,0,5,6,10,13,8,7,2] [12] [] t212226 = true := by
  decide +kernel
def t212225 : CertTree := (.conflictDup 0 3 7 10)
theorem t212225_ok : checkTreeNode 11 72 14 [1,3,13,5,6,10,0,8,7,2] [12] [] t212225 = true := by
  decide +kernel
def t212224 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212224_ok : checkTreeNode 11 72 14 [1,3,0,5,6,10,0,8,7,2] [13,12] [] t212224 = true := by
  decide +kernel
def t212223 : CertTree := (.conflictDup 4 6 7 10)
theorem t212223_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,8,10,7,2] [12] [] t212223 = true := by
  decide +kernel
def t212222 : CertTree := (.conflictDup 0 3 7 9)
theorem t212222_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,8,10,7,2] [12] [] t212222 = true := by
  decide +kernel
def t212221 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212221_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,8,10,7,2] [13,12] [] t212221 = true := by
  decide +kernel
def t212220 : CertTree := (.conflictDup 3 6 6 8)
theorem t212220_ok : checkTreeNode 11 72 14 [1,3,0,5,6,10,8,13,7,2] [12] [] t212220 = true := by
  decide +kernel
def t212219 : CertTree := (.conflictDup 2 4 5 7)
theorem t212219_ok : checkTreeNode 11 72 14 [1,3,13,5,6,10,8,0,7,2] [12] [] t212219 = true := by
  decide +kernel
def t212218 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212218_ok : checkTreeNode 11 72 14 [1,3,0,5,6,10,8,0,7,2] [13,12] [] t212218 = true := by
  decide +kernel
def t212217 : CertTree := (.conflictDup 1 4 7 9)
theorem t212217_ok : checkTreeNode 11 72 14 [1,3,12,5,6,8,10,13,7,2] [] [] t212217 = true := by
  decide +kernel
def t212216 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212216_ok : checkTreeNode 11 72 14 [1,3,12,5,6,8,10,0,7,2] [13] [] t212216 = true := by
  decide +kernel
def t212215 : CertTree := (.advance 4 6 t222384)
theorem t212215_ok : checkTreeNode 11 72 14 [1,3,0,5,6,8,10,13,7,2] [12] [] t212215 = true := by
  dsimp only [t212215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222384_ok]
  decide +kernel
def t212214 : CertTree := (.conflictDup 2 4 5 7)
theorem t212214_ok : checkTreeNode 11 72 14 [1,3,13,5,6,8,10,0,7,2] [12] [] t212214 = true := by
  decide +kernel
def t212213 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212213_ok : checkTreeNode 11 72 14 [1,3,0,5,6,8,10,0,7,2] [13,12] [] t212213 = true := by
  decide +kernel
def t212212 : CertTree := (.conflictDup 0 3 7 10)
theorem t212212_ok : checkTreeNode 11 72 14 [1,3,13,5,6,12,9,7,8,2] [] [] t212212 = true := by
  decide +kernel
def t212211 : CertTree := (.branch false t222382 [(2,t222383)])
theorem t212211_ok : checkTreeNode 11 72 14 [1,3,0,5,6,12,9,7,8,2] [13] [] t212211 = true := by
  dsimp only [t212211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222382_ok,t222383_ok]
  decide +kernel
def t212210 : CertTree := (.conflictDup 3 6 6 9)
theorem t212210_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,9,7,8,2] [12] [] t212210 = true := by
  decide +kernel
def t212209 : CertTree := (.conflictDup 0 3 7 10)
theorem t212209_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,9,7,8,2] [12] [] t212209 = true := by
  decide +kernel
def t212208 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212208_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,9,7,8,2] [13,12] [] t212208 = true := by
  decide +kernel
def t212207 : CertTree := (.conflictDup 4 6 7 10)
theorem t212207_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,7,9,8,2] [12] [] t212207 = true := by
  decide +kernel
def t212206 : CertTree := (.conflictDup 0 3 7 9)
theorem t212206_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,7,9,8,2] [12] [] t212206 = true := by
  decide +kernel
def t212205 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212205_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,7,9,8,2] [13,12] [] t212205 = true := by
  decide +kernel
def t212204 : CertTree := (.conflictDup 3 6 6 8)
theorem t212204_ok : checkTreeNode 11 72 14 [1,3,0,5,6,9,7,13,8,2] [12] [] t212204 = true := by
  decide +kernel
def t212203 : CertTree := (.conflictDup 1 3 5 7)
theorem t212203_ok : checkTreeNode 11 72 14 [1,3,13,5,6,9,7,0,8,2] [12] [] t212203 = true := by
  decide +kernel
def t212202 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212202_ok : checkTreeNode 11 72 14 [1,3,0,5,6,9,7,0,8,2] [13,12] [] t212202 = true := by
  decide +kernel
def t212201 : CertTree := (.branch false t222379 [(2,t222380),(6,t222381)])
theorem t212201_ok : checkTreeNode 11 72 14 [1,3,0,5,6,7,0,9,8,2] [12] [] t212201 = true := by
  dsimp only [t212201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222379_ok,t222380_ok,t222381_ok]
  decide +kernel
def t212200 : CertTree := (.branch false t222376 [(2,t222377),(7,t222378)])
theorem t212200_ok : checkTreeNode 11 72 14 [1,3,0,5,6,7,9,0,8,2] [12] [] t212200 = true := by
  dsimp only [t212200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222376_ok,t222377_ok,t222378_ok]
  decide +kernel
def t192290 : CertTree := (.conflictDup 4 6 6 8)
theorem t192290_ok : checkTreeNode 11 72 13 [1,3,0,5,6,12,10,8,7,2] [] [] t192290 = true := by
  decide +kernel
def t192289 : CertTree := (.conflictDup 2 4 7 10)
theorem t192289_ok : checkTreeNode 11 72 13 [1,3,12,5,6,0,10,8,7,2] [] [] t192289 = true := by
  decide +kernel
def t192288 : CertTree := (.branch false t212229 [(2,t212230),(5,t212231)])
theorem t192288_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,10,8,7,2] [12] [] t192288 = true := by
  dsimp only [t192288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212229_ok,t212230_ok,t212231_ok]
  decide +kernel
def t192287 : CertTree := (.branch false t212227 [(2,t212228)])
theorem t192287_ok : checkTreeNode 11 72 13 [1,3,0,5,6,10,12,8,7,2] [] [] t192287 = true := by
  dsimp only [t192287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212227_ok,t212228_ok]
  decide +kernel
def t192286 : CertTree := (.conflictDup 2 4 7 10)
theorem t192286_ok : checkTreeNode 11 72 13 [1,3,12,5,6,10,0,8,7,2] [] [] t192286 = true := by
  decide +kernel
def t192285 : CertTree := (.branch false t212224 [(2,t212225),(6,t212226)])
theorem t192285_ok : checkTreeNode 11 72 13 [1,3,0,5,6,10,0,8,7,2] [12] [] t192285 = true := by
  dsimp only [t192285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212224_ok,t212225_ok,t212226_ok]
  decide +kernel
def t192284 : CertTree := (.conflictDup 4 6 6 8)
theorem t192284_ok : checkTreeNode 11 72 13 [1,3,0,5,6,12,8,10,7,2] [] [] t192284 = true := by
  decide +kernel
def t192283 : CertTree := (.conflictDup 2 4 7 9)
theorem t192283_ok : checkTreeNode 11 72 13 [1,3,12,5,6,0,8,10,7,2] [] [] t192283 = true := by
  decide +kernel
def t192282 : CertTree := (.branch false t212221 [(2,t212222),(5,t212223)])
theorem t192282_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,8,10,7,2] [12] [] t192282 = true := by
  dsimp only [t192282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212221_ok,t212222_ok,t212223_ok]
  decide +kernel
def t192281 : CertTree := (.conflictDup 3 6 7 10)
theorem t192281_ok : checkTreeNode 11 72 13 [1,3,0,5,6,10,8,12,7,2] [] [] t192281 = true := by
  decide +kernel
def t192280 : CertTree := (.conflictDup 0 3 4 6)
theorem t192280_ok : checkTreeNode 11 72 13 [1,3,12,5,6,10,8,0,7,2] [] [] t192280 = true := by
  decide +kernel
def t192279 : CertTree := (.branch false t212218 [(2,t212219),(7,t212220)])
theorem t192279_ok : checkTreeNode 11 72 13 [1,3,0,5,6,10,8,0,7,2] [12] [] t192279 = true := by
  dsimp only [t192279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212218_ok,t212219_ok,t212220_ok]
  decide +kernel
def t192278 : CertTree := (.conflictDup 2 5 7 10)
theorem t192278_ok : checkTreeNode 11 72 13 [1,3,10,5,6,0,8,12,7,2] [] [] t192278 = true := by
  decide +kernel
def t192277 : CertTree := (.conflictDup 1 4 4 6)
theorem t192277_ok : checkTreeNode 11 72 13 [1,3,10,5,6,12,8,0,7,2] [] [] t192277 = true := by
  decide +kernel
def t192276 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192276_ok : checkTreeNode 11 72 13 [1,3,10,5,6,0,8,0,7,2] [12] [] t192276 = true := by
  decide +kernel
def t192275 : CertTree := (.conflictDup 3 6 7 9)
theorem t192275_ok : checkTreeNode 11 72 13 [1,3,0,5,6,8,10,12,7,2] [] [] t192275 = true := by
  decide +kernel
def t192274 : CertTree := (.branch false t212216 [(7,t212217)])
theorem t192274_ok : checkTreeNode 11 72 13 [1,3,12,5,6,8,10,0,7,2] [] [] t192274 = true := by
  dsimp only [t192274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212216_ok,t212217_ok]
  decide +kernel
def t192273 : CertTree := (.branch false t212213 [(2,t212214),(7,t212215)])
theorem t192273_ok : checkTreeNode 11 72 13 [1,3,0,5,6,8,10,0,7,2] [12] [] t192273 = true := by
  dsimp only [t192273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212213_ok,t212214_ok,t212215_ok]
  decide +kernel
def t192272 : CertTree := (.branch false t212211 [(2,t212212)])
theorem t192272_ok : checkTreeNode 11 72 13 [1,3,0,5,6,12,9,7,8,2] [] [] t192272 = true := by
  dsimp only [t192272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212211_ok,t212212_ok]
  decide +kernel
def t192271 : CertTree := (.conflictDup 2 4 7 10)
theorem t192271_ok : checkTreeNode 11 72 13 [1,3,12,5,6,0,9,7,8,2] [] [] t192271 = true := by
  decide +kernel
def t192270 : CertTree := (.branch false t212208 [(2,t212209),(5,t212210)])
theorem t192270_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,9,7,8,2] [12] [] t192270 = true := by
  dsimp only [t192270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212208_ok,t212209_ok,t212210_ok]
  decide +kernel
def t192269 : CertTree := (.conflictDup 5 7 7 10)
theorem t192269_ok : checkTreeNode 11 72 13 [1,3,0,5,6,12,7,9,8,2] [] [] t192269 = true := by
  decide +kernel
def t192268 : CertTree := (.conflictDup 2 4 7 9)
theorem t192268_ok : checkTreeNode 11 72 13 [1,3,12,5,6,0,7,9,8,2] [] [] t192268 = true := by
  decide +kernel
def t192267 : CertTree := (.branch false t212205 [(2,t212206),(5,t212207)])
theorem t192267_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,7,9,8,2] [12] [] t192267 = true := by
  dsimp only [t192267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212205_ok,t212206_ok,t212207_ok]
  decide +kernel
def t192266 : CertTree := (.conflictDup 4 7 7 10)
theorem t192266_ok : checkTreeNode 11 72 13 [1,3,0,5,6,9,7,12,8,2] [] [] t192266 = true := by
  decide +kernel
def t192265 : CertTree := (.conflictDup 0 3 5 7)
theorem t192265_ok : checkTreeNode 11 72 13 [1,3,12,5,6,9,7,0,8,2] [] [] t192265 = true := by
  decide +kernel
def t192264 : CertTree := (.branch false t212202 [(2,t212203),(7,t212204)])
theorem t192264_ok : checkTreeNode 11 72 13 [1,3,0,5,6,9,7,0,8,2] [12] [] t192264 = true := by
  dsimp only [t192264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212202_ok,t212203_ok,t212204_ok]
  decide +kernel
def t192263 : CertTree := (.conflictDup 5 7 7 10)
theorem t192263_ok : checkTreeNode 11 72 13 [1,3,0,5,6,7,12,9,8,2] [] [] t192263 = true := by
  decide +kernel
def t192262 : CertTree := (.conflictDup 2 4 7 9)
theorem t192262_ok : checkTreeNode 11 72 13 [1,3,12,5,6,7,0,9,8,2] [] [] t192262 = true := by
  decide +kernel
def t192261 : CertTree := (.advance 4 6 t212201)
theorem t192261_ok : checkTreeNode 11 72 13 [1,3,0,5,6,7,0,9,8,2] [12] [] t192261 = true := by
  dsimp only [t192261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212201_ok]
  decide +kernel
def t192260 : CertTree := (.conflictDup 4 7 7 10)
theorem t192260_ok : checkTreeNode 11 72 13 [1,3,0,5,6,7,9,12,8,2] [] [] t192260 = true := by
  decide +kernel
def t192259 : CertTree := (.conflictDup 0 3 5 7)
theorem t192259_ok : checkTreeNode 11 72 13 [1,3,12,5,6,7,9,0,8,2] [] [] t192259 = true := by
  decide +kernel
def t192258 : CertTree := (.advance 4 6 t212200)
theorem t192258_ok : checkTreeNode 11 72 13 [1,3,0,5,6,7,9,0,8,2] [12] [] t192258 = true := by
  dsimp only [t192258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212200_ok]
  decide +kernel
def t192257 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192257_ok : checkTreeNode 11 72 13 [1,3,5,0,11,10,7,6,12,2] [] [] t192257 = true := by
  decide +kernel
def t192256 : CertTree := (.conflictDup 3 5 5 8)
theorem t192256_ok : checkTreeNode 11 72 13 [1,3,5,12,11,10,7,6,0,2] [] [] t192256 = true := by
  decide +kernel
def t192255 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192255_ok : checkTreeNode 11 72 13 [1,3,5,0,11,10,7,6,0,2] [12] [] t192255 = true := by
  decide +kernel
def t192254 : CertTree := (.conflictDup 0 4 7 10)
theorem t192254_ok : checkTreeNode 11 72 13 [1,3,5,11,0,10,7,6,12,2] [] [] t192254 = true := by
  decide +kernel
def t192253 : CertTree := (.conflictDup 3 5 5 8)
theorem t192253_ok : checkTreeNode 11 72 13 [1,3,5,11,12,10,7,6,0,2] [] [] t192253 = true := by
  decide +kernel
def t192252 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t192252_ok : checkTreeNode 11 72 13 [1,3,5,11,0,10,7,6,0,2] [12] [] t192252 = true := by
  decide +kernel
def t192251 : CertTree := (.conflictDup 5 7 7 9)
theorem t192251_ok : checkTreeNode 11 72 13 [1,3,5,0,10,11,7,6,12,2] [] [] t192251 = true := by
  decide +kernel
def t192250 : CertTree := (.conflictDup 0 4 4 6)
theorem t192250_ok : checkTreeNode 11 72 13 [1,3,5,12,10,11,7,6,0,2] [] [] t192250 = true := by
  decide +kernel
def t192249 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192249_ok : checkTreeNode 11 72 13 [1,3,5,0,10,11,7,6,0,2] [12] [] t192249 = true := by
  decide +kernel
def t192248 : CertTree := (.conflictDup 0 4 7 10)
theorem t192248_ok : checkTreeNode 11 72 13 [1,3,5,11,10,0,7,6,12,2] [] [] t192248 = true := by
  decide +kernel
def t192247 : CertTree := (.conflictDup 1 4 5 7)
theorem t192247_ok : checkTreeNode 11 72 13 [1,3,5,11,10,12,7,6,0,2] [] [] t192247 = true := by
  decide +kernel
def t192246 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t192246_ok : checkTreeNode 11 72 13 [1,3,5,11,10,0,7,6,0,2] [12] [] t192246 = true := by
  decide +kernel
def t192245 : CertTree := (.conflictDup 1 4 7 9)
theorem t192245_ok : checkTreeNode 11 72 13 [1,3,5,10,11,0,7,6,12,2] [] [] t192245 = true := by
  decide +kernel
def t192244 : CertTree := (.conflictDup 0 4 5 7)
theorem t192244_ok : checkTreeNode 11 72 13 [1,3,5,10,11,12,7,6,0,2] [] [] t192244 = true := by
  decide +kernel
def t192243 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t192243_ok : checkTreeNode 11 72 13 [1,3,5,10,11,0,7,6,0,2] [12] [] t192243 = true := by
  decide +kernel
def t192242 : CertTree := (.conflictDup 4 6 7 9)
theorem t192242_ok : checkTreeNode 11 72 13 [1,3,5,0,11,7,10,6,12,2] [] [] t192242 = true := by
  decide +kernel
def t192241 : CertTree := (.conflictDup 3 5 5 8)
theorem t192241_ok : checkTreeNode 11 72 13 [1,3,5,12,11,7,10,6,0,2] [] [] t192241 = true := by
  decide +kernel
def t192240 : CertTree := (.dual 8 [(1,p 0x54a4a058a41842082102),(1,p 0x2929122106),(2,p 0x4a52)] [])
theorem t192240_ok : checkTreeNode 11 72 13 [1,3,5,0,11,7,10,6,0,2] [12] [] t192240 = true := by
  decide +kernel
def t192239 : CertTree := (.conflictDup 0 4 7 10)
theorem t192239_ok : checkTreeNode 11 72 13 [1,3,5,11,10,7,0,6,12,2] [] [] t192239 = true := by
  decide +kernel
def t192238 : CertTree := (.conflictDup 1 4 5 7)
theorem t192238_ok : checkTreeNode 11 72 13 [1,3,5,11,10,7,12,6,0,2] [] [] t192238 = true := by
  decide +kernel
def t192237 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192237_ok : checkTreeNode 11 72 13 [1,3,5,11,10,7,0,6,0,2] [12] [] t192237 = true := by
  decide +kernel
def t192236 : CertTree := (.conflictDup 4 6 7 10)
theorem t192236_ok : checkTreeNode 11 72 13 [1,3,5,0,7,12,10,6,11,2] [] [] t192236 = true := by
  decide +kernel
def t192235 : CertTree := (.conflictDup 3 5 7 10)
theorem t192235_ok : checkTreeNode 11 72 13 [1,3,5,12,7,0,10,6,11,2] [] [] t192235 = true := by
  decide +kernel
def t192234 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t192234_ok : checkTreeNode 11 72 13 [1,3,5,0,7,0,10,6,11,2] [12] [] t192234 = true := by
  decide +kernel
def t192233 : CertTree := (.conflictDup 4 6 7 9)
theorem t192233_ok : checkTreeNode 11 72 13 [1,3,5,0,7,11,10,6,12,2] [] [] t192233 = true := by
  decide +kernel
def t192232 : CertTree := (.conflictDup 1 5 5 8)
theorem t192232_ok : checkTreeNode 11 72 13 [1,3,5,12,7,11,10,6,0,2] [] [] t192232 = true := by
  decide +kernel
def t192231 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t192231_ok : checkTreeNode 11 72 13 [1,3,5,0,7,11,10,6,0,2] [12] [] t192231 = true := by
  decide +kernel
def t192230 : CertTree := (.conflictDup 0 4 7 10)
theorem t192230_ok : checkTreeNode 11 72 13 [1,3,5,11,7,10,0,6,12,2] [] [] t192230 = true := by
  decide +kernel
def t192229 : CertTree := (.conflictDup 3 5 6 8)
theorem t192229_ok : checkTreeNode 11 72 13 [1,3,5,11,7,10,12,6,0,2] [] [] t192229 = true := by
  decide +kernel
def t192228 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t192228_ok : checkTreeNode 11 72 13 [1,3,5,11,7,10,0,6,0,2] [12] [] t192228 = true := by
  decide +kernel
def t163009 : CertTree := (.branch false t192288 [(2,t192289),(5,t192290)])
theorem t163009_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,10,8,7,2] [] [] t163009 = true := by
  dsimp only [t163009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192288_ok,t192289_ok,t192290_ok]
  decide +kernel
def t163008 : CertTree := (.branch false t192285 [(2,t192286),(6,t192287)])
theorem t163008_ok : checkTreeNode 11 72 12 [1,3,0,5,6,10,0,8,7,2] [] [] t163008 = true := by
  dsimp only [t163008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192285_ok,t192286_ok,t192287_ok]
  decide +kernel
def t163007 : CertTree := (.branch false t192282 [(2,t192283),(5,t192284)])
theorem t163007_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,8,10,7,2] [] [] t163007 = true := by
  dsimp only [t163007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192282_ok,t192283_ok,t192284_ok]
  decide +kernel
def t163006 : CertTree := (.branch false t192279 [(2,t192280),(7,t192281)])
theorem t163006_ok : checkTreeNode 11 72 12 [1,3,0,5,6,10,8,0,7,2] [] [] t163006 = true := by
  dsimp only [t163006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192279_ok,t192280_ok,t192281_ok]
  decide +kernel
def t163005 : CertTree := (.branch false t192276 [(5,t192277),(7,t192278)])
theorem t163005_ok : checkTreeNode 11 72 12 [1,3,10,5,6,0,8,0,7,2] [] [] t163005 = true := by
  dsimp only [t163005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192276_ok,t192277_ok,t192278_ok]
  decide +kernel
def t163004 : CertTree := (.branch false t192273 [(2,t192274),(7,t192275)])
theorem t163004_ok : checkTreeNode 11 72 12 [1,3,0,5,6,8,10,0,7,2] [] [] t163004 = true := by
  dsimp only [t163004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192273_ok,t192274_ok,t192275_ok]
  decide +kernel
def t163003 : CertTree := (.branch false t192270 [(2,t192271),(5,t192272)])
theorem t163003_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,9,7,8,2] [] [] t163003 = true := by
  dsimp only [t163003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192270_ok,t192271_ok,t192272_ok]
  decide +kernel
def t163002 : CertTree := (.branch false t192267 [(2,t192268),(5,t192269)])
theorem t163002_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,7,9,8,2] [] [] t163002 = true := by
  dsimp only [t163002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192267_ok,t192268_ok,t192269_ok]
  decide +kernel
def t163001 : CertTree := (.branch false t192264 [(2,t192265),(7,t192266)])
theorem t163001_ok : checkTreeNode 11 72 12 [1,3,0,5,6,9,7,0,8,2] [] [] t163001 = true := by
  dsimp only [t163001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192264_ok,t192265_ok,t192266_ok]
  decide +kernel
def t163000 : CertTree := (.branch false t192261 [(2,t192262),(6,t192263)])
theorem t163000_ok : checkTreeNode 11 72 12 [1,3,0,5,6,7,0,9,8,2] [] [] t163000 = true := by
  dsimp only [t163000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192261_ok,t192262_ok,t192263_ok]
  decide +kernel
def t162999 : CertTree := (.branch false t192258 [(2,t192259),(7,t192260)])
theorem t162999_ok : checkTreeNode 11 72 12 [1,3,0,5,6,7,9,0,8,2] [] [] t162999 = true := by
  dsimp only [t162999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192258_ok,t192259_ok,t192260_ok]
  decide +kernel
def t162998 : CertTree := (.conflictDup 6 8 8 10)
theorem t162998_ok : checkTreeNode 11 72 12 [1,3,5,0,0,10,7,6,11,2] [] [] t162998 = true := by
  decide +kernel
def t162997 : CertTree := (.branch false t192255 [(3,t192256),(8,t192257)])
theorem t162997_ok : checkTreeNode 11 72 12 [1,3,5,0,11,10,7,6,0,2] [] [] t162997 = true := by
  dsimp only [t162997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192255_ok,t192256_ok,t192257_ok]
  decide +kernel
def t162996 : CertTree := (.branch false t192252 [(4,t192253),(8,t192254)])
theorem t162996_ok : checkTreeNode 11 72 12 [1,3,5,11,0,10,7,6,0,2] [] [] t162996 = true := by
  dsimp only [t162996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192252_ok,t192253_ok,t192254_ok]
  decide +kernel
def t162995 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e25262268a41852082902),(185,p 0x54a4a0524e25262258a41852082902),(617,p 0x54a4a0524e25262258a41842082102),(247,p 0x2a525029272258a41842082102),(185,p 0x2a525029271e58a41842082102),(62,p 0x94a4294a)] [])
theorem t162995_ok : checkTreeNode 11 72 12 [1,3,5,0,0,10,7,6,0,2] [11] [] t162995 = true := by
  decide +kernel
def t162994 : CertTree := (.conflictDup 6 8 8 10)
theorem t162994_ok : checkTreeNode 11 72 12 [1,3,5,0,10,0,7,6,11,2] [] [] t162994 = true := by
  decide +kernel
def t162993 : CertTree := (.branch false t192249 [(3,t192250),(8,t192251)])
theorem t162993_ok : checkTreeNode 11 72 12 [1,3,5,0,10,11,7,6,0,2] [] [] t162993 = true := by
  dsimp only [t162993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192249_ok,t192250_ok,t192251_ok]
  decide +kernel
def t162992 : CertTree := (.branch false t192246 [(5,t192247),(8,t192248)])
theorem t162992_ok : checkTreeNode 11 72 12 [1,3,5,11,10,0,7,6,0,2] [] [] t162992 = true := by
  dsimp only [t162992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192246_ok,t192247_ok,t192248_ok]
  decide +kernel
def t162991 : CertTree := (.dual 10002 [(395,p 0x54a4a0524e54831468a41852082102),(789,p 0x54a4a0524e44631458a41852082102),(132,p 0x15292822318a24420c2104),(263,p 0x1529281a318a24420c2104),(132,p 0x2a52503463142108),(1973,p 0x318c)] [])
theorem t162991_ok : checkTreeNode 11 72 12 [1,3,5,0,10,0,7,6,0,2] [11] [] t162991 = true := by
  decide +kernel
def t162990 : CertTree := (.conflictDup 6 8 8 10)
theorem t162990_ok : checkTreeNode 11 72 12 [1,3,5,10,0,0,7,6,11,2] [] [] t162990 = true := by
  decide +kernel
def t162989 : CertTree := (.conflictDup 1 4 5 7)
theorem t162989_ok : checkTreeNode 11 72 12 [1,3,5,10,0,11,7,6,0,2] [] [] t162989 = true := by
  decide +kernel
def t162988 : CertTree := (.branch false t192243 [(5,t192244),(8,t192245)])
theorem t162988_ok : checkTreeNode 11 72 12 [1,3,5,10,11,0,7,6,0,2] [] [] t162988 = true := by
  dsimp only [t162988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192243_ok,t192244_ok,t192245_ok]
  decide +kernel
def t162987 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t162987_ok : checkTreeNode 11 72 12 [1,3,5,10,0,0,7,6,0,2] [11] [] t162987 = true := by
  decide +kernel
def t162986 : CertTree := (.conflictDup 5 7 7 9)
theorem t162986_ok : checkTreeNode 11 72 12 [1,3,5,0,0,7,10,6,11,2] [] [] t162986 = true := by
  decide +kernel
def t162985 : CertTree := (.branch false t192240 [(3,t192241),(8,t192242)])
theorem t162985_ok : checkTreeNode 11 72 12 [1,3,5,0,11,7,10,6,0,2] [] [] t162985 = true := by
  dsimp only [t162985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192240_ok,t192241_ok,t192242_ok]
  decide +kernel
def t162984 : CertTree := (.conflictDup 2 4 6 8)
theorem t162984_ok : checkTreeNode 11 72 12 [1,3,5,11,0,7,10,6,0,2] [] [] t162984 = true := by
  decide +kernel
def t162983 : CertTree := (.dual 8 [(1,p 0x2a525029271e68a41842082102),(1,p 0x29291a2108)] [])
theorem t162983_ok : checkTreeNode 11 72 12 [1,3,5,0,0,7,10,6,0,2] [11] [] t162983 = true := by
  decide +kernel
def t162982 : CertTree := (.conflictDup 4 6 7 9)
theorem t162982_ok : checkTreeNode 11 72 12 [1,3,5,0,10,7,0,6,11,2] [] [] t162982 = true := by
  decide +kernel
def t162981 : CertTree := (.conflictDup 4 6 6 8)
theorem t162981_ok : checkTreeNode 11 72 12 [1,3,5,0,10,7,11,6,0,2] [] [] t162981 = true := by
  decide +kernel
def t162980 : CertTree := (.branch false t192237 [(6,t192238),(8,t192239)])
theorem t162980_ok : checkTreeNode 11 72 12 [1,3,5,11,10,7,0,6,0,2] [] [] t162980 = true := by
  dsimp only [t162980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192237_ok,t192238_ok,t192239_ok]
  decide +kernel
def t162979 : CertTree := (.dual 8 [(1,p 0x54a4a0a90730739468a41842082102),(1,p 0x14948739c2108)] [])
theorem t162979_ok : checkTreeNode 11 72 12 [1,3,5,0,10,7,0,6,0,2] [11] [] t162979 = true := by
  decide +kernel
def t162978 : CertTree := (.conflictDup 0 4 7 10)
theorem t162978_ok : checkTreeNode 11 72 12 [1,3,5,10,0,7,0,6,11,2] [] [] t162978 = true := by
  decide +kernel
def t162977 : CertTree := (.conflictDup 1 4 5 7)
theorem t162977_ok : checkTreeNode 11 72 12 [1,3,5,10,0,7,11,6,0,2] [] [] t162977 = true := by
  decide +kernel
def t162976 : CertTree := (.conflictDup 1 4 4 6)
theorem t162976_ok : checkTreeNode 11 72 12 [1,3,5,10,11,7,0,6,0,2] [] [] t162976 = true := by
  decide +kernel
def t162975 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t162975_ok : checkTreeNode 11 72 12 [1,3,5,10,0,7,0,6,0,2] [11] [] t162975 = true := by
  decide +kernel
def t162974 : CertTree := (.branch false t192234 [(3,t192235),(5,t192236)])
theorem t162974_ok : checkTreeNode 11 72 12 [1,3,5,0,7,0,10,6,11,2] [] [] t162974 = true := by
  dsimp only [t162974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192234_ok,t192235_ok,t192236_ok]
  decide +kernel
def t162973 : CertTree := (.branch false t192231 [(3,t192232),(8,t192233)])
theorem t162973_ok : checkTreeNode 11 72 12 [1,3,5,0,7,11,10,6,0,2] [] [] t162973 = true := by
  dsimp only [t162973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192231_ok,t192232_ok,t192233_ok]
  decide +kernel
def t162972 : CertTree := (.conflictDup 2 4 6 8)
theorem t162972_ok : checkTreeNode 11 72 12 [1,3,5,11,7,0,10,6,0,2] [] [] t162972 = true := by
  decide +kernel
def t162971 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44731468a41842082102),(1,p 0x52523463142108)] [])
theorem t162971_ok : checkTreeNode 11 72 12 [1,3,5,0,7,0,10,6,0,2] [11] [] t162971 = true := by
  decide +kernel
def t162970 : CertTree := (.conflictDup 4 6 7 9)
theorem t162970_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,0,6,11,2] [] [] t162970 = true := by
  decide +kernel
def t162969 : CertTree := (.conflictDup 4 6 6 8)
theorem t162969_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,11,6,0,2] [] [] t162969 = true := by
  decide +kernel
def t162968 : CertTree := (.branch false t192228 [(6,t192229),(8,t192230)])
theorem t162968_ok : checkTreeNode 11 72 12 [1,3,5,11,7,10,0,6,0,2] [] [] t162968 = true := by
  dsimp only [t162968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192228_ok,t192229_ok,t192230_ok]
  decide +kernel
def t162967 : CertTree := (.dual 8 [(1,p 0x54a4a0a90730739468a41842082102),(1,p 0x14948739c2108)] [])
theorem t162967_ok : checkTreeNode 11 72 12 [1,3,5,0,7,10,0,6,0,2] [11] [] t162967 = true := by
  decide +kernel
def t162966 : CertTree := (.conflictDup 0 4 7 10)
theorem t162966_ok : checkTreeNode 11 72 12 [1,3,5,10,7,0,0,6,11,2] [] [] t162966 = true := by
  decide +kernel
def t162965 : CertTree := (.conflictDup 3 5 6 8)
theorem t162965_ok : checkTreeNode 11 72 12 [1,3,5,10,7,0,11,6,0,2] [] [] t162965 = true := by
  decide +kernel
def t162964 : CertTree := (.conflictDup 1 4 4 6)
theorem t162964_ok : checkTreeNode 11 72 12 [1,3,5,10,7,11,0,6,0,2] [] [] t162964 = true := by
  decide +kernel
def t162963 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t162963_ok : checkTreeNode 11 72 12 [1,3,5,10,7,0,0,6,0,2] [11] [] t162963 = true := by
  decide +kernel
def t126447 : CertTree := (.advance 3 5 t163009)
theorem t126447_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,10,8,7,2] [] [] t126447 = true := by
  dsimp only [t126447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163009_ok]
  decide +kernel
def t126446 : CertTree := (.advance 3 5 t163008)
theorem t126446_ok : checkTreeNode 11 72 11 [1,3,0,5,6,10,0,8,7,2] [] [] t126446 = true := by
  dsimp only [t126446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163008_ok]
  decide +kernel
def t126445 : CertTree := (.conflictDup 2 4 7 9)
theorem t126445_ok : checkTreeNode 11 72 11 [1,3,10,5,6,0,0,8,7,2] [] [] t126445 = true := by
  decide +kernel
def t126444 : CertTree := (.dual 16 [(1,p 0x153c731431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t126444_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,0,8,7,2] [10] [] t126444 = true := by
  decide +kernel
def t126443 : CertTree := (.advance 3 5 t163007)
theorem t126443_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,8,10,7,2] [] [] t126443 = true := by
  dsimp only [t126443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163007_ok]
  decide +kernel
def t126442 : CertTree := (.advance 3 5 t163006)
theorem t126442_ok : checkTreeNode 11 72 11 [1,3,0,5,6,10,8,0,7,2] [] [] t126442 = true := by
  dsimp only [t126442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163006_ok]
  decide +kernel
def t126441 : CertTree := (.advance 3 5 t163005)
theorem t126441_ok : checkTreeNode 11 72 11 [1,3,10,5,6,0,8,0,7,2] [] [] t126441 = true := by
  dsimp only [t126441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163005_ok]
  decide +kernel
def t126440 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t126440_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,8,0,7,2] [10] [] t126440 = true := by
  decide +kernel
def t126439 : CertTree := (.conflictDup 3 6 7 10)
theorem t126439_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,0,10,7,2] [] [] t126439 = true := by
  decide +kernel
def t126438 : CertTree := (.advance 3 5 t163004)
theorem t126438_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,10,0,7,2] [] [] t126438 = true := by
  dsimp only [t126438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163004_ok]
  decide +kernel
def t126437 : CertTree := (.conflictDup 0 3 4 6)
theorem t126437_ok : checkTreeNode 11 72 11 [1,3,10,5,6,8,0,0,7,2] [] [] t126437 = true := by
  decide +kernel
def t126436 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t126436_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,0,0,7,2] [10] [] t126436 = true := by
  decide +kernel
def t126435 : CertTree := (.advance 3 5 t163003)
theorem t126435_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,9,7,8,2] [] [] t126435 = true := by
  dsimp only [t126435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163003_ok]
  decide +kernel
def t126434 : CertTree := (.conflictDup 3 6 7 10)
theorem t126434_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,9,7,10,2] [] [] t126434 = true := by
  decide +kernel
def t126433 : CertTree := (.conflictDup 1 5 5 8)
theorem t126433_ok : checkTreeNode 11 72 11 [1,3,10,5,6,8,9,7,0,2] [] [] t126433 = true := by
  decide +kernel
def t126432 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t126432_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,9,7,0,2] [10] [] t126432 = true := by
  decide +kernel
def t126431 : CertTree := (.conflictDup 3 6 7 10)
theorem t126431_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,0,7,10,2] [9] [] t126431 = true := by
  decide +kernel
def t126430 : CertTree := (.dual 10002 [(370,p 0xa94940a49c4a4c34618830c2),(618,p 0x54a4a0524e2c518828c2),(308,p 0x2a4a50),(741,p 0x5252),(1296,p 0x4a52)] [])
theorem t126430_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,10,7,0,2] [9] [] t126430 = true := by
  decide +kernel
def t126429 : CertTree := (.conflictDup 0 3 4 6)
theorem t126429_ok : checkTreeNode 11 72 11 [1,3,10,5,6,8,0,7,0,2] [9] [] t126429 = true := by
  decide +kernel
def t126428 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126428_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,0,7,0,2] [10,9] [] t126428 = true := by
  decide +kernel
def t126427 : CertTree := (.advance 3 5 t163002)
theorem t126427_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,7,9,8,2] [] [] t126427 = true := by
  dsimp only [t126427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163002_ok]
  decide +kernel
def t126426 : CertTree := (.advance 3 5 t163001)
theorem t126426_ok : checkTreeNode 11 72 11 [1,3,0,5,6,9,7,0,8,2] [] [] t126426 = true := by
  dsimp only [t126426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163001_ok]
  decide +kernel
def t126425 : CertTree := (.conflictDup 4 7 7 10)
theorem t126425_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,7,9,10,2] [] [] t126425 = true := by
  decide +kernel
def t126424 : CertTree := (.conflictDup 1 5 5 8)
theorem t126424_ok : checkTreeNode 11 72 11 [1,3,10,5,6,8,7,9,0,2] [] [] t126424 = true := by
  decide +kernel
def t126423 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t126423_ok : checkTreeNode 11 72 11 [1,3,0,5,6,8,7,9,0,2] [10] [] t126423 = true := by
  decide +kernel
def t126422 : CertTree := (.advance 3 5 t163000)
theorem t126422_ok : checkTreeNode 11 72 11 [1,3,0,5,6,7,0,9,8,2] [] [] t126422 = true := by
  dsimp only [t126422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163000_ok]
  decide +kernel
def t126421 : CertTree := (.advance 3 5 t162999)
theorem t126421_ok : checkTreeNode 11 72 11 [1,3,0,5,6,7,9,0,8,2] [] [] t126421 = true := by
  dsimp only [t126421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162999_ok]
  decide +kernel
def t126420 : CertTree := (.conflictDup 3 6 7 9)
theorem t126420_ok : checkTreeNode 11 72 11 [1,3,0,5,6,7,9,8,10,2] [] [] t126420 = true := by
  decide +kernel
def t126419 : CertTree := (.conflictDup 1 5 5 8)
theorem t126419_ok : checkTreeNode 11 72 11 [1,3,10,5,6,7,9,8,0,2] [] [] t126419 = true := by
  decide +kernel
def t126418 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t126418_ok : checkTreeNode 11 72 11 [1,3,0,5,6,7,9,8,0,2] [10] [] t126418 = true := by
  decide +kernel
def t126417 : CertTree := (.conflictDup 4 7 7 10)
theorem t126417_ok : checkTreeNode 11 72 11 [1,3,0,5,6,7,8,9,10,2] [] [] t126417 = true := by
  decide +kernel
def t126416 : CertTree := (.conflictDup 1 5 5 8)
theorem t126416_ok : checkTreeNode 11 72 11 [1,3,10,5,6,7,8,9,0,2] [] [] t126416 = true := by
  decide +kernel
def t126415 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t126415_ok : checkTreeNode 11 72 11 [1,3,0,5,6,7,8,9,0,2] [10] [] t126415 = true := by
  decide +kernel
def t126414 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t126414_ok : checkTreeNode 11 72 11 [1,3,5,0,0,0,7,6,10,2] [] [] t126414 = true := by
  decide +kernel
def t126413 : CertTree := (.branch false t162995 [(3,t162996),(4,t162997),(8,t162998)])
theorem t126413_ok : checkTreeNode 11 72 11 [1,3,5,0,0,10,7,6,0,2] [] [] t126413 = true := by
  dsimp only [t126413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162995_ok,t162996_ok,t162997_ok,t162998_ok]
  decide +kernel
def t126412 : CertTree := (.branch false t162991 [(3,t162992),(5,t162993),(8,t162994)])
theorem t126412_ok : checkTreeNode 11 72 11 [1,3,5,0,10,0,7,6,0,2] [] [] t126412 = true := by
  dsimp only [t126412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162991_ok,t162992_ok,t162993_ok,t162994_ok]
  decide +kernel
def t126411 : CertTree := (.branch false t162987 [(4,t162988),(5,t162989),(8,t162990)])
theorem t126411_ok : checkTreeNode 11 72 11 [1,3,5,10,0,0,7,6,0,2] [] [] t126411 = true := by
  dsimp only [t126411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162987_ok,t162988_ok,t162989_ok,t162990_ok]
  decide +kernel
def t126410 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t126410_ok : checkTreeNode 11 72 11 [1,3,5,0,0,0,7,6,0,2] [10] [] t126410 = true := by
  decide +kernel
def t126409 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t126409_ok : checkTreeNode 11 72 11 [1,3,5,0,0,7,0,6,10,2] [] [] t126409 = true := by
  decide +kernel
def t126408 : CertTree := (.branch false t162983 [(3,t162984),(4,t162985),(8,t162986)])
theorem t126408_ok : checkTreeNode 11 72 11 [1,3,5,0,0,7,10,6,0,2] [] [] t126408 = true := by
  dsimp only [t126408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162983_ok,t162984_ok,t162985_ok,t162986_ok]
  decide +kernel
def t126407 : CertTree := (.branch false t162979 [(3,t162980),(6,t162981),(8,t162982)])
theorem t126407_ok : checkTreeNode 11 72 11 [1,3,5,0,10,7,0,6,0,2] [] [] t126407 = true := by
  dsimp only [t126407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162979_ok,t162980_ok,t162981_ok,t162982_ok]
  decide +kernel
def t126406 : CertTree := (.branch false t162975 [(4,t162976),(6,t162977),(8,t162978)])
theorem t126406_ok : checkTreeNode 11 72 11 [1,3,5,10,0,7,0,6,0,2] [] [] t126406 = true := by
  dsimp only [t126406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162975_ok,t162976_ok,t162977_ok,t162978_ok]
  decide +kernel
def t126405 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t126405_ok : checkTreeNode 11 72 11 [1,3,5,0,0,7,0,6,0,2] [10] [] t126405 = true := by
  decide +kernel
def t126404 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t126404_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,0,6,10,2] [] [] t126404 = true := by
  decide +kernel
def t126403 : CertTree := (.branch false t162971 [(3,t162972),(5,t162973),(8,t162974)])
theorem t126403_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,10,6,0,2] [] [] t126403 = true := by
  dsimp only [t126403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162971_ok,t162972_ok,t162973_ok,t162974_ok]
  decide +kernel
def t126402 : CertTree := (.branch false t162967 [(3,t162968),(6,t162969),(8,t162970)])
theorem t126402_ok : checkTreeNode 11 72 11 [1,3,5,0,7,10,0,6,0,2] [] [] t126402 = true := by
  dsimp only [t126402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162967_ok,t162968_ok,t162969_ok,t162970_ok]
  decide +kernel
def t126401 : CertTree := (.branch false t162963 [(5,t162964),(6,t162965),(8,t162966)])
theorem t126401_ok : checkTreeNode 11 72 11 [1,3,5,10,7,0,0,6,0,2] [] [] t126401 = true := by
  dsimp only [t126401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162963_ok,t162964_ok,t162965_ok,t162966_ok]
  decide +kernel
def t126400 : CertTree := (.dual 8 [(1,p 0xa94941544731468a41842082102),(1,p 0x14948f3463142108)] [])
theorem t126400_ok : checkTreeNode 11 72 11 [1,3,5,0,7,0,0,6,0,2] [10] [] t126400 = true := by
  decide +kernel
def t87309 : CertTree := (.branch false t126444 [(2,t126445),(5,t126446),(6,t126447)])
theorem t87309_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,0,8,7,2] [] [] t87309 = true := by
  dsimp only [t87309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126444_ok,t126445_ok,t126446_ok,t126447_ok]
  decide +kernel
def t87308 : CertTree := (.branch false t126440 [(2,t126441),(5,t126442),(7,t126443)])
theorem t87308_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,8,0,7,2] [] [] t87308 = true := by
  dsimp only [t87308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126440_ok,t126441_ok,t126442_ok,t126443_ok]
  decide +kernel
def t87307 : CertTree := (.branch false t126436 [(2,t126437),(6,t126438),(7,t126439)])
theorem t87307_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,0,0,7,2] [] [] t87307 = true := by
  dsimp only [t87307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126436_ok,t126437_ok,t126438_ok,t126439_ok]
  decide +kernel
def t87306 : CertTree := (.advance 8 10 t126435)
theorem t87306_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,9,7,8,2] [] [] t87306 = true := by
  dsimp only [t87306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126435_ok]
  decide +kernel
def t87305 : CertTree := (.conflictDup 4 6 7 9)
theorem t87305_ok : checkTreeNode 11 72 10 [1,3,0,5,6,9,0,7,8,2] [] [] t87305 = true := by
  decide +kernel
def t87304 : CertTree := (.conflictDup 1 4 7 10)
theorem t87304_ok : checkTreeNode 11 72 10 [1,3,9,5,6,0,0,7,8,2] [] [] t87304 = true := by
  decide +kernel
def t87303 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t87303_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,0,7,8,2] [9] [] t87303 = true := by
  decide +kernel
def t87302 : CertTree := (.conflictDup 3 5 8 10)
theorem t87302_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,8,7,9,2] [] [] t87302 = true := by
  decide +kernel
def t87301 : CertTree := (.conflictDup 4 6 6 8)
theorem t87301_ok : checkTreeNode 11 72 10 [1,3,0,5,6,9,8,7,0,2] [] [] t87301 = true := by
  decide +kernel
def t87300 : CertTree := (.dual 8 [(1,p 0x2a52503c73143188),(1,p 0x1529281e318a)] [])
theorem t87300_ok : checkTreeNode 11 72 10 [1,3,9,5,6,0,8,7,0,2] [] [] t87300 = true := by
  decide +kernel
def t87299 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87299_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,8,7,0,2] [9] [] t87299 = true := by
  decide +kernel
def t87298 : CertTree := (.conflictDup 3 5 8 10)
theorem t87298_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,0,7,9,2] [] [] t87298 = true := by
  decide +kernel
def t87297 : CertTree := (.branch false t126432 [(2,t126433),(8,t126434)])
theorem t87297_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,9,7,0,2] [] [] t87297 = true := by
  dsimp only [t87297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126432_ok,t126433_ok,t126434_ok]
  decide +kernel
def t87296 : CertTree := (.conflictDup 2 4 4 6)
theorem t87296_ok : checkTreeNode 11 72 10 [1,3,9,5,6,8,0,7,0,2] [] [] t87296 = true := by
  decide +kernel
def t87295 : CertTree := (.branch false t126428 [(2,t126429),(6,t126430),(8,t126431)])
theorem t87295_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,0,7,0,2] [9] [] t87295 = true := by
  dsimp only [t87295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126428_ok,t126429_ok,t126430_ok,t126431_ok]
  decide +kernel
def t87294 : CertTree := (.advance 8 10 t126427)
theorem t87294_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,7,9,8,2] [] [] t87294 = true := by
  dsimp only [t87294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126427_ok]
  decide +kernel
def t87293 : CertTree := (.advance 8 10 t126426)
theorem t87293_ok : checkTreeNode 11 72 10 [1,3,0,5,6,9,7,0,8,2] [] [] t87293 = true := by
  dsimp only [t87293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126426_ok]
  decide +kernel
def t87292 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t87292_ok : checkTreeNode 11 72 10 [1,3,9,5,6,0,7,0,8,2] [] [] t87292 = true := by
  decide +kernel
def t87291 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t87291_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,7,0,8,2] [9] [] t87291 = true := by
  decide +kernel
def t87290 : CertTree := (.conflictDup 3 5 8 10)
theorem t87290_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,7,8,9,2] [] [] t87290 = true := by
  decide +kernel
def t87289 : CertTree := (.conflictDup 4 6 6 8)
theorem t87289_ok : checkTreeNode 11 72 10 [1,3,0,5,6,9,7,8,0,2] [] [] t87289 = true := by
  decide +kernel
def t87288 : CertTree := (.dual 8 [(1,p 0x2a52503c73143188),(1,p 0x1529281e318a)] [])
theorem t87288_ok : checkTreeNode 11 72 10 [1,3,9,5,6,0,7,8,0,2] [] [] t87288 = true := by
  decide +kernel
def t87287 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87287_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,7,8,0,2] [9] [] t87287 = true := by
  decide +kernel
def t87286 : CertTree := (.conflictDup 3 5 8 10)
theorem t87286_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,7,0,9,2] [] [] t87286 = true := by
  decide +kernel
def t87285 : CertTree := (.branch false t126423 [(2,t126424),(8,t126425)])
theorem t87285_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,7,9,0,2] [] [] t87285 = true := by
  dsimp only [t87285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126423_ok,t126424_ok,t126425_ok]
  decide +kernel
def t87284 : CertTree := (.conflictDup 2 4 4 6)
theorem t87284_ok : checkTreeNode 11 72 10 [1,3,9,5,6,8,7,0,0,2] [] [] t87284 = true := by
  decide +kernel
def t87283 : CertTree := (.dual 10000 [(556,p 0x2aa948388418420a2c518828c2),(555,p 0x1554a41c420c2c518828c2),(1667,p 0x2a4210)] [])
theorem t87283_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,7,0,0,2] [9] [] t87283 = true := by
  decide +kernel
def t87282 : CertTree := (.advance 8 10 t126422)
theorem t87282_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,9,8,2] [] [] t87282 = true := by
  dsimp only [t87282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126422_ok]
  decide +kernel
def t87281 : CertTree := (.advance 8 10 t126421)
theorem t87281_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,9,0,8,2] [] [] t87281 = true := by
  dsimp only [t87281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126421_ok]
  decide +kernel
def t87280 : CertTree := (.conflictDup 0 3 4 6)
theorem t87280_ok : checkTreeNode 11 72 10 [1,3,9,5,6,7,0,0,8,2] [] [] t87280 = true := by
  decide +kernel
def t87279 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t87279_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,0,8,2] [9] [] t87279 = true := by
  decide +kernel
def t87278 : CertTree := (.conflictDup 3 5 8 10)
theorem t87278_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,8,9,2] [] [] t87278 = true := by
  decide +kernel
def t87277 : CertTree := (.branch false t126418 [(2,t126419),(8,t126420)])
theorem t87277_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,9,8,0,2] [] [] t87277 = true := by
  dsimp only [t87277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126418_ok,t126419_ok,t126420_ok]
  decide +kernel
def t87276 : CertTree := (.conflictDup 0 3 4 6)
theorem t87276_ok : checkTreeNode 11 72 10 [1,3,9,5,6,7,0,8,0,2] [] [] t87276 = true := by
  decide +kernel
def t87275 : CertTree := (.dual 10001 [(781,p 0x54a4a0a90730839439c834518828c2),(313,p 0x1529282239cc2c418820c2),(2031,p 0xa4a439ce)] [])
theorem t87275_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,8,0,2] [9] [] t87275 = true := by
  decide +kernel
def t87274 : CertTree := (.conflictDup 3 5 8 10)
theorem t87274_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,8,0,9,2] [] [] t87274 = true := by
  decide +kernel
def t87273 : CertTree := (.branch false t126415 [(2,t126416),(8,t126417)])
theorem t87273_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,8,9,0,2] [] [] t87273 = true := by
  dsimp only [t87273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126415_ok,t126416_ok,t126417_ok]
  decide +kernel
def t87272 : CertTree := (.conflictDup 0 3 4 6)
theorem t87272_ok : checkTreeNode 11 72 10 [1,3,9,5,6,7,8,0,0,2] [] [] t87272 = true := by
  decide +kernel
def t87271 : CertTree := (.dual 10002 [(370,p 0x5552907128308414420834618830c2),(618,p 0x1554a41c420c2c518828c2),(308,p 0x2a4a10),(741,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t87271_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,8,0,0,2] [9] [] t87271 = true := by
  decide +kernel
def t87270 : CertTree := (.branch false t126410 [(3,t126411),(4,t126412),(5,t126413),(8,t126414)])
theorem t87270_ok : checkTreeNode 11 72 10 [1,3,5,0,0,0,7,6,0,2] [] [] t87270 = true := by
  dsimp only [t87270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126410_ok,t126411_ok,t126412_ok,t126413_ok,t126414_ok]
  decide +kernel
def t87269 : CertTree := (.branch false t126405 [(3,t126406),(4,t126407),(6,t126408),(8,t126409)])
theorem t87269_ok : checkTreeNode 11 72 10 [1,3,5,0,0,7,0,6,0,2] [] [] t87269 = true := by
  dsimp only [t87269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126405_ok,t126406_ok,t126407_ok,t126408_ok,t126409_ok]
  decide +kernel
def t87268 : CertTree := (.branch false t126400 [(3,t126401),(5,t126402),(6,t126403),(8,t126404)])
theorem t87268_ok : checkTreeNode 11 72 10 [1,3,5,0,7,0,0,6,0,2] [] [] t87268 = true := by
  dsimp only [t87268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126400_ok,t126401_ok,t126402_ok,t126403_ok,t126404_ok]
  decide +kernel
def t52421 : CertTree := (.advance 8 10 t87309)
theorem t52421_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,8,7,2] [] [] t52421 = true := by
  dsimp only [t52421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87309_ok]
  decide +kernel
def t52420 : CertTree := (.advance 8 10 t87308)
theorem t52420_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,8,0,7,2] [] [] t52420 = true := by
  dsimp only [t52420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87308_ok]
  decide +kernel
def t52419 : CertTree := (.advance 8 10 t87307)
theorem t52419_ok : checkTreeNode 11 72 9 [1,3,0,5,6,8,0,0,7,2] [] [] t52419 = true := by
  dsimp only [t52419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87307_ok]
  decide +kernel
def t52418 : CertTree := (.conflictDup 1 3 3 5)
theorem t52418_ok : checkTreeNode 11 72 9 [1,3,8,5,6,0,0,0,7,2] [] [] t52418 = true := by
  decide +kernel
def t52417 : CertTree := (.dual 10000 [(1111,p 0x5533c731431882c518828c2),(4445,p 0x89e318c)] [])
theorem t52417_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,0,7,2] [8] [] t52417 = true := by
  decide +kernel
def t52416 : CertTree := (.branch false t87303 [(2,t87304),(5,t87305),(6,t87306)])
theorem t52416_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,7,8,2] [] [] t52416 = true := by
  dsimp only [t52416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87303_ok,t87304_ok,t87305_ok,t87306_ok]
  decide +kernel
def t52415 : CertTree := (.branch false t87299 [(2,t87300),(5,t87301),(8,t87302)])
theorem t52415_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,8,7,0,2] [] [] t52415 = true := by
  dsimp only [t52415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87299_ok,t87300_ok,t87301_ok,t87302_ok]
  decide +kernel
def t52414 : CertTree := (.branch false t87295 [(2,t87296),(6,t87297),(8,t87298)])
theorem t52414_ok : checkTreeNode 11 72 9 [1,3,0,5,6,8,0,7,0,2] [] [] t52414 = true := by
  dsimp only [t52414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87295_ok,t87296_ok,t87297_ok,t87298_ok]
  decide +kernel
def t52413 : CertTree := (.conflictDup 1 3 3 5)
theorem t52413_ok : checkTreeNode 11 72 9 [1,3,8,5,6,0,0,7,0,2] [] [] t52413 = true := by
  decide +kernel
def t52412 : CertTree := (.dual 5001 [(379,p 0xa94941544831439882c518828c2),(227,p 0xa9494113c631431882c418820c2),(909,p 0x29291e318c)] [])
theorem t52412_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,7,0,2] [8] [] t52412 = true := by
  decide +kernel
def t52411 : CertTree := (.branch false t87291 [(2,t87292),(5,t87293),(7,t87294)])
theorem t52411_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,7,0,8,2] [] [] t52411 = true := by
  dsimp only [t52411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87291_ok,t87292_ok,t87293_ok,t87294_ok]
  decide +kernel
def t52410 : CertTree := (.branch false t87287 [(2,t87288),(5,t87289),(8,t87290)])
theorem t52410_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,7,8,0,2] [] [] t52410 = true := by
  dsimp only [t52410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87287_ok,t87288_ok,t87289_ok,t87290_ok]
  decide +kernel
def t52409 : CertTree := (.branch false t87283 [(2,t87284),(7,t87285),(8,t87286)])
theorem t52409_ok : checkTreeNode 11 72 9 [1,3,0,5,6,8,7,0,0,2] [] [] t52409 = true := by
  dsimp only [t52409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87283_ok,t87284_ok,t87285_ok,t87286_ok]
  decide +kernel
def t52408 : CertTree := (.conflictDup 1 3 3 5)
theorem t52408_ok : checkTreeNode 11 72 9 [1,3,8,5,6,0,7,0,0,2] [] [] t52408 = true := by
  decide +kernel
def t52407 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44731439882c518828c2),(1667,p 0x548420318c)] [])
theorem t52407_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,7,0,0,2] [8] [] t52407 = true := by
  decide +kernel
def t52406 : CertTree := (.branch false t87279 [(2,t87280),(6,t87281),(7,t87282)])
theorem t52406_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,0,8,2] [] [] t52406 = true := by
  dsimp only [t52406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87279_ok,t87280_ok,t87281_ok,t87282_ok]
  decide +kernel
def t52405 : CertTree := (.branch false t87275 [(2,t87276),(6,t87277),(8,t87278)])
theorem t52405_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,8,0,2] [] [] t52405 = true := by
  dsimp only [t52405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87275_ok,t87276_ok,t87277_ok,t87278_ok]
  decide +kernel
def t52404 : CertTree := (.branch false t87271 [(2,t87272),(7,t87273),(8,t87274)])
theorem t52404_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,8,0,0,2] [] [] t52404 = true := by
  dsimp only [t52404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87271_ok,t87272_ok,t87273_ok,t87274_ok]
  decide +kernel
def t52403 : CertTree := (.conflictDup 2 4 4 6)
theorem t52403_ok : checkTreeNode 11 72 9 [1,3,8,5,6,7,0,0,0,2] [] [] t52403 = true := by
  decide +kernel
def t52402 : CertTree := (.dual 5000 [(341,p 0xaaaa90730839439c834518828c2),(227,p 0x55544739839ca2c418820c2),(1023,p 0xaa239ce)] [])
theorem t52402_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,0,0,2] [8] [] t52402 = true := by
  decide +kernel
def t52401 : CertTree := (.advance 0 3 t87270)
theorem t52401_ok : checkTreeNode 11 72 9 [1,3,5,0,0,0,7,6,0,2] [] [] t52401 = true := by
  dsimp only [t52401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87270_ok]
  decide +kernel
def t52400 : CertTree := (.advance 0 3 t87269)
theorem t52400_ok : checkTreeNode 11 72 9 [1,3,5,0,0,7,0,6,0,2] [] [] t52400 = true := by
  dsimp only [t52400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87269_ok]
  decide +kernel
def t52399 : CertTree := (.advance 0 3 t87268)
theorem t52399_ok : checkTreeNode 11 72 9 [1,3,5,0,7,0,0,6,0,2] [] [] t52399 = true := by
  dsimp only [t52399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87268_ok]
  decide +kernel
def t26871 : CertTree := (.branch false t52417 [(2,t52418),(5,t52419),(6,t52420),(7,t52421)])
theorem t26871_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,0,7,2] [] [] t26871 = true := by
  dsimp only [t26871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52417_ok,t52418_ok,t52419_ok,t52420_ok,t52421_ok]
  decide +kernel
def t26870 : CertTree := (.branch false t52412 [(2,t52413),(5,t52414),(6,t52415),(8,t52416)])
theorem t26870_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,7,0,2] [] [] t26870 = true := by
  dsimp only [t26870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52412_ok,t52413_ok,t52414_ok,t52415_ok,t52416_ok]
  decide +kernel
def t26869 : CertTree := (.branch false t52407 [(2,t52408),(5,t52409),(7,t52410),(8,t52411)])
theorem t26869_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,7,0,0,2] [] [] t26869 = true := by
  dsimp only [t26869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52407_ok,t52408_ok,t52409_ok,t52410_ok,t52411_ok]
  decide +kernel
def t26868 : CertTree := (.branch false t52402 [(2,t52403),(6,t52404),(7,t52405),(8,t52406)])
theorem t26868_ok : checkTreeNode 11 72 8 [1,3,0,5,6,7,0,0,0,2] [] [] t26868 = true := by
  dsimp only [t26868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52402_ok,t52403_ok,t52404_ok,t52405_ok,t52406_ok]
  decide +kernel
def t26867 : CertTree := (.conflictDup 0 3 3 5)
theorem t26867_ok : checkTreeNode 11 72 8 [1,3,7,5,6,0,0,0,0,2] [] [] t26867 = true := by
  decide +kernel
def t26866 : CertTree := (.dual 10 [(1,p 0x1555544731439882c518828c2),(1,p 0x1544f34631418c6),(1,p 0x2a89e318c)] [])
theorem t26866_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,0,0,2] [7] [] t26866 = true := by
  decide +kernel
def t26865 : CertTree := (.conflictDup 0 3 8 10)
theorem t26865_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,0,6,7,2] [] [] t26865 = true := by
  decide +kernel
def t26864 : CertTree := (.advance 1 3 t52401)
theorem t26864_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,7,6,0,2] [] [] t26864 = true := by
  dsimp only [t26864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52401_ok]
  decide +kernel
def t26863 : CertTree := (.advance 1 3 t52400)
theorem t26863_ok : checkTreeNode 11 72 8 [1,3,5,0,0,7,0,6,0,2] [] [] t26863 = true := by
  dsimp only [t26863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52400_ok]
  decide +kernel
def t26862 : CertTree := (.advance 1 3 t52399)
theorem t26862_ok : checkTreeNode 11 72 8 [1,3,5,0,7,0,0,6,0,2] [] [] t26862 = true := by
  dsimp only [t26862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52399_ok]
  decide +kernel
def t26861 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t26861_ok : checkTreeNode 11 72 8 [1,3,5,7,0,0,0,6,0,2] [] [] t26861 = true := by
  decide +kernel
def t26860 : CertTree := (.dual 10002 [(395,p 0x1529282aaa268a41852082102),(789,p 0x1529282a89a58a41852082102),(132,p 0xa94941144d24420c2104),(263,p 0xa94941134d24420c2104),(132,p 0x1529282269a2108),(1842,p 0x1a294a),(131,p 0x318c)] [])
theorem t26860_ok : checkTreeNode 11 72 8 [1,3,5,0,0,0,0,6,0,2] [7] [] t26860 = true := by
  decide +kernel
def t11068 : CertTree := (.branch false t26866 [(2,t26867),(5,t26868),(6,t26869),(7,t26870),(8,t26871)])
theorem t11068_ok : checkTreeNode 11 72 7 [1,3,0,5,6,0,0,0,0,2] [] [] t11068 = true := by
  dsimp only [t11068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26866_ok,t26867_ok,t26868_ok,t26869_ok,t26870_ok,t26871_ok]
  decide +kernel
def t11067 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t11067_ok : checkTreeNode 11 72 7 [1,3,6,5,0,0,0,0,0,2] [] [] t11067 = true := by
  decide +kernel
def t11066 : CertTree := (.dual 10003 [(1429,p 0x2aaa689e31482c418820c2),(1428,p 0xaa279a294a)] [])
theorem t11066_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,0,0,2] [6] [] t11066 = true := by
  decide +kernel
def t11065 : CertTree := (.conflictDup 1 3 8 10)
theorem t11065_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,0,0,6,2] [] [] t11065 = true := by
  decide +kernel
def t11064 : CertTree := (.branch false t26860 [(3,t26861),(4,t26862),(5,t26863),(6,t26864),(8,t26865)])
theorem t11064_ok : checkTreeNode 11 72 7 [1,3,5,0,0,0,0,6,0,2] [] [] t11064 = true := by
  dsimp only [t11064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26860_ok,t26861_ok,t26862_ok,t26863_ok,t26864_ok,t26865_ok]
  decide +kernel
end Pure11L72
