import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230107 : CertTree := (.conflictDup 1 4 7 10)
theorem t230107_ok : checkTreeNode 11 72 18 [1,4,10,11,7,9,3,17,6,2] [13] [] t230107 = true := by
  decide +kernel
def t230106 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230106_ok : checkTreeNode 11 72 18 [1,4,10,11,7,9,3,0,6,2] [17,13] [] t230106 = true := by
  decide +kernel
def t229262 : CertTree := (.conflictDup 1 4 7 10)
theorem t229262_ok : checkTreeNode 11 72 17 [1,4,9,11,12,7,3,16,6,2] [15] [] t229262 = true := by
  decide +kernel
def t229261 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229261_ok : checkTreeNode 11 72 17 [1,4,9,11,12,7,3,0,6,2] [16,15] [] t229261 = true := by
  decide +kernel
def t229260 : CertTree := (.branch false t230106 [(7,t230107)])
theorem t229260_ok : checkTreeNode 11 72 17 [1,4,10,11,7,9,3,0,6,2] [13] [] t229260 = true := by
  dsimp only [t229260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230106_ok,t230107_ok]
  decide +kernel
def t229259 : CertTree := (.conflictDup 1 4 7 10)
theorem t229259_ok : checkTreeNode 11 72 17 [1,4,9,11,7,12,3,16,6,2] [10] [] t229259 = true := by
  decide +kernel
def t229258 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229258_ok : checkTreeNode 11 72 17 [1,4,9,11,7,12,3,0,6,2] [16,10] [] t229258 = true := by
  decide +kernel
def t229257 : CertTree := (.conflictDup 0 4 7 9)
theorem t229257_ok : checkTreeNode 11 72 17 [1,4,10,7,11,9,3,16,6,2] [13] [] t229257 = true := by
  decide +kernel
def t229256 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229256_ok : checkTreeNode 11 72 17 [1,4,10,7,11,9,3,0,6,2] [16,13] [] t229256 = true := by
  decide +kernel
def t227225 : CertTree := (.conflictDup 3 5 7 10)
theorem t227225_ok : checkTreeNode 11 72 16 [1,4,9,11,12,7,3,15,6,2] [] [] t227225 = true := by
  decide +kernel
def t227224 : CertTree := (.branch false t229261 [(7,t229262)])
theorem t227224_ok : checkTreeNode 11 72 16 [1,4,9,11,12,7,3,0,6,2] [15] [] t227224 = true := by
  dsimp only [t227224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229261_ok,t229262_ok]
  decide +kernel
def t227223 : CertTree := (.advance 4 6 t229260)
theorem t227223_ok : checkTreeNode 11 72 16 [1,4,10,11,7,9,3,0,6,2] [13] [] t227223 = true := by
  dsimp only [t227223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229260_ok]
  decide +kernel
def t227222 : CertTree := (.branch false t229258 [(7,t229259)])
theorem t227222_ok : checkTreeNode 11 72 16 [1,4,9,11,7,12,3,0,6,2] [10] [] t227222 = true := by
  dsimp only [t227222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229258_ok,t229259_ok]
  decide +kernel
def t227221 : CertTree := (.branch false t229256 [(7,t229257)])
theorem t227221_ok : checkTreeNode 11 72 16 [1,4,10,7,11,9,3,0,6,2] [13] [] t227221 = true := by
  dsimp only [t227221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229256_ok,t229257_ok]
  decide +kernel
def t227220 : CertTree := (.conflictDup 1 5 5 10)
theorem t227220_ok : checkTreeNode 11 72 16 [1,4,7,15,9,14,3,10,6,2] [] [] t227220 = true := by
  decide +kernel
def t227219 : CertTree := (.dual 1 [] [])
theorem t227219_ok : checkTreeNode 11 72 16 [1,4,7,0,9,14,3,10,6,2] [15] [] t227219 = true := by
  decide +kernel
def t227218 : CertTree := (.conflictDup 3 5 7 10)
theorem t227218_ok : checkTreeNode 11 72 16 [1,4,7,14,9,10,3,15,6,2] [] [] t227218 = true := by
  decide +kernel
def t227217 : CertTree := (.dual 1 [] [])
theorem t227217_ok : checkTreeNode 11 72 16 [1,4,7,14,9,10,3,0,6,2] [15] [] t227217 = true := by
  decide +kernel
def t227216 : CertTree := (.conflictDup 3 5 7 10)
theorem t227216_ok : checkTreeNode 11 72 16 [1,4,7,9,14,10,3,15,6,2] [] [] t227216 = true := by
  decide +kernel
def t227215 : CertTree := (.dual 1 [] [])
theorem t227215_ok : checkTreeNode 11 72 16 [1,4,7,9,14,10,3,0,6,2] [15] [] t227215 = true := by
  decide +kernel
def t223384 : CertTree := (.conflictDup 3 5 7 9)
theorem t223384_ok : checkTreeNode 11 72 15 [1,4,13,11,9,7,3,14,6,2] [12] [] t223384 = true := by
  decide +kernel
def t223383 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223383_ok : checkTreeNode 11 72 15 [1,4,13,11,9,7,3,0,6,2] [14,12] [] t223383 = true := by
  decide +kernel
def t223382 : CertTree := (.conflictDup 2 4 6 10)
theorem t223382_ok : checkTreeNode 11 72 15 [1,4,13,12,9,7,3,14,6,2] [11] [] t223382 = true := by
  decide +kernel
def t223381 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223381_ok : checkTreeNode 11 72 15 [1,4,13,12,9,7,3,0,6,2] [14,11] [] t223381 = true := by
  decide +kernel
def t223380 : CertTree := (.conflictDup 4 7 7 10)
theorem t223380_ok : checkTreeNode 11 72 15 [1,4,11,9,12,7,3,14,6,2] [13] [] t223380 = true := by
  decide +kernel
def t223379 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223379_ok : checkTreeNode 11 72 15 [1,4,11,9,12,7,3,0,6,2] [14,13] [] t223379 = true := by
  decide +kernel
def t223378 : CertTree := (.conflictDup 3 5 7 10)
theorem t223378_ok : checkTreeNode 11 72 15 [1,4,12,9,13,7,3,14,6,2] [11] [] t223378 = true := by
  decide +kernel
def t223377 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223377_ok : checkTreeNode 11 72 15 [1,4,12,9,13,7,3,0,6,2] [14,11] [] t223377 = true := by
  decide +kernel
def t223376 : CertTree := (.branch false t227224 [(7,t227225)])
theorem t223376_ok : checkTreeNode 11 72 15 [1,4,9,11,12,7,3,0,6,2] [] [] t223376 = true := by
  dsimp only [t223376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227224_ok,t227225_ok]
  decide +kernel
def t223375 : CertTree := (.advance 0 3 t227223)
theorem t223375_ok : checkTreeNode 11 72 15 [1,4,10,11,7,9,3,0,6,2] [13] [] t223375 = true := by
  dsimp only [t223375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227223_ok]
  decide +kernel
def t223374 : CertTree := (.advance 5 7 t227222)
theorem t223374_ok : checkTreeNode 11 72 15 [1,4,9,11,7,12,3,0,6,2] [10] [] t223374 = true := by
  dsimp only [t223374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227222_ok]
  decide +kernel
def t223373 : CertTree := (.conflictDup 4 7 7 9)
theorem t223373_ok : checkTreeNode 11 72 15 [1,4,11,12,7,10,3,14,6,2] [9] [] t223373 = true := by
  decide +kernel
def t223372 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223372_ok : checkTreeNode 11 72 15 [1,4,11,12,7,10,3,0,6,2] [14,9] [] t223372 = true := by
  decide +kernel
def t223371 : CertTree := (.advance 0 3 t227221)
theorem t223371_ok : checkTreeNode 11 72 15 [1,4,10,7,11,9,3,0,6,2] [13] [] t223371 = true := by
  dsimp only [t223371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227221_ok]
  decide +kernel
def t223370 : CertTree := (.conflictDup 2 4 7 10)
theorem t223370_ok : checkTreeNode 11 72 15 [1,4,14,7,11,9,3,13,6,2] [10] [] t223370 = true := by
  decide +kernel
def t223369 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223369_ok : checkTreeNode 11 72 15 [1,4,0,7,11,9,3,13,6,2] [14,10] [] t223369 = true := by
  decide +kernel
def t223368 : CertTree := (.conflictDup 1 3 7 9)
theorem t223368_ok : checkTreeNode 11 72 15 [1,4,14,7,9,10,3,12,6,2] [11] [] t223368 = true := by
  decide +kernel
def t223367 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223367_ok : checkTreeNode 11 72 15 [1,4,0,7,9,10,3,12,6,2] [14,11] [] t223367 = true := by
  decide +kernel
def t223366 : CertTree := (.branch false t227219 [(3,t227220)])
theorem t223366_ok : checkTreeNode 11 72 15 [1,4,7,0,9,14,3,10,6,2] [] [] t223366 = true := by
  dsimp only [t223366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227219_ok,t227220_ok]
  decide +kernel
def t223365 : CertTree := (.conflictDup 2 4 6 10)
theorem t223365_ok : checkTreeNode 11 72 15 [1,4,7,14,9,0,3,10,6,2] [] [] t223365 = true := by
  decide +kernel
def t223364 : CertTree := (.dual 1 [] [])
theorem t223364_ok : checkTreeNode 11 72 15 [1,4,7,0,9,0,3,10,6,2] [14] [] t223364 = true := by
  decide +kernel
def t223363 : CertTree := (.conflictDup 4 7 7 10)
theorem t223363_ok : checkTreeNode 11 72 15 [1,4,7,0,9,10,3,14,6,2] [] [] t223363 = true := by
  decide +kernel
def t223362 : CertTree := (.branch false t227217 [(7,t227218)])
theorem t223362_ok : checkTreeNode 11 72 15 [1,4,7,14,9,10,3,0,6,2] [] [] t223362 = true := by
  dsimp only [t223362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227217_ok,t227218_ok]
  decide +kernel
def t223361 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t223361_ok : checkTreeNode 11 72 15 [1,4,7,0,9,10,3,0,6,2] [14] [] t223361 = true := by
  decide +kernel
def t223360 : CertTree := (.conflictDup 1 4 7 9)
theorem t223360_ok : checkTreeNode 11 72 15 [1,4,7,9,0,10,3,14,6,2] [] [] t223360 = true := by
  decide +kernel
def t223359 : CertTree := (.branch false t227215 [(7,t227216)])
theorem t223359_ok : checkTreeNode 11 72 15 [1,4,7,9,14,10,3,0,6,2] [] [] t223359 = true := by
  dsimp only [t223359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227215_ok,t227216_ok]
  decide +kernel
def t223358 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t223358_ok : checkTreeNode 11 72 15 [1,4,7,9,0,10,3,0,6,2] [14] [] t223358 = true := by
  decide +kernel
def t214305 : CertTree := (.conflictDup 4 6 6 10)
theorem t214305_ok : checkTreeNode 11 72 14 [1,4,0,11,13,7,3,9,6,2] [] [] t214305 = true := by
  decide +kernel
def t214304 : CertTree := (.conflictDup 1 3 7 10)
theorem t214304_ok : checkTreeNode 11 72 14 [1,4,13,11,0,7,3,9,6,2] [] [] t214304 = true := by
  decide +kernel
def t214303 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214303_ok : checkTreeNode 11 72 14 [1,4,0,11,0,7,3,9,6,2] [13] [] t214303 = true := by
  decide +kernel
def t214302 : CertTree := (.conflictDup 4 7 7 9)
theorem t214302_ok : checkTreeNode 11 72 14 [1,4,0,11,9,7,3,13,6,2] [12] [] t214302 = true := by
  decide +kernel
def t214301 : CertTree := (.branch false t223383 [(7,t223384)])
theorem t214301_ok : checkTreeNode 11 72 14 [1,4,13,11,9,7,3,0,6,2] [12] [] t214301 = true := by
  dsimp only [t214301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223383_ok,t223384_ok]
  decide +kernel
def t214300 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214300_ok : checkTreeNode 11 72 14 [1,4,0,11,9,7,3,0,6,2] [13,12] [] t214300 = true := by
  decide +kernel
def t214299 : CertTree := (.conflictDup 3 5 7 10)
theorem t214299_ok : checkTreeNode 11 72 14 [1,4,0,12,9,7,3,13,6,2] [11] [] t214299 = true := by
  decide +kernel
def t214298 : CertTree := (.branch false t223381 [(7,t223382)])
theorem t214298_ok : checkTreeNode 11 72 14 [1,4,13,12,9,7,3,0,6,2] [11] [] t214298 = true := by
  dsimp only [t214298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223381_ok,t223382_ok]
  decide +kernel
def t214297 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214297_ok : checkTreeNode 11 72 14 [1,4,0,12,9,7,3,0,6,2] [13,11] [] t214297 = true := by
  decide +kernel
def t214296 : CertTree := (.conflictDup 4 7 7 10)
theorem t214296_ok : checkTreeNode 11 72 14 [1,4,0,9,11,7,3,13,6,2] [12] [] t214296 = true := by
  decide +kernel
def t214295 : CertTree := (.conflictDup 0 3 4 6)
theorem t214295_ok : checkTreeNode 11 72 14 [1,4,13,9,11,7,3,0,6,2] [12] [] t214295 = true := by
  decide +kernel
def t214294 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214294_ok : checkTreeNode 11 72 14 [1,4,0,9,11,7,3,0,6,2] [13,12] [] t214294 = true := by
  decide +kernel
def t214293 : CertTree := (.conflictDup 3 5 7 10)
theorem t214293_ok : checkTreeNode 11 72 14 [1,4,11,9,12,7,3,13,6,2] [] [] t214293 = true := by
  decide +kernel
def t214292 : CertTree := (.branch false t223379 [(7,t223380)])
theorem t214292_ok : checkTreeNode 11 72 14 [1,4,11,9,12,7,3,0,6,2] [13] [] t214292 = true := by
  dsimp only [t214292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223379_ok,t223380_ok]
  decide +kernel
def t214291 : CertTree := (.conflictDup 1 4 6 10)
theorem t214291_ok : checkTreeNode 11 72 14 [1,4,11,9,0,7,3,13,6,2] [12] [] t214291 = true := by
  decide +kernel
def t214290 : CertTree := (.conflictDup 2 4 4 6)
theorem t214290_ok : checkTreeNode 11 72 14 [1,4,11,9,13,7,3,0,6,2] [12] [] t214290 = true := by
  decide +kernel
def t214289 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214289_ok : checkTreeNode 11 72 14 [1,4,11,9,0,7,3,0,6,2] [13,12] [] t214289 = true := by
  decide +kernel
def t214288 : CertTree := (.conflictDup 3 5 7 10)
theorem t214288_ok : checkTreeNode 11 72 14 [1,4,0,9,12,7,3,13,6,2] [11] [] t214288 = true := by
  decide +kernel
def t214287 : CertTree := (.conflictDup 2 4 4 7)
theorem t214287_ok : checkTreeNode 11 72 14 [1,4,13,9,12,7,3,0,6,2] [11] [] t214287 = true := by
  decide +kernel
def t214286 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214286_ok : checkTreeNode 11 72 14 [1,4,0,9,12,7,3,0,6,2] [13,11] [] t214286 = true := by
  decide +kernel
def t214285 : CertTree := (.conflictDup 2 4 7 10)
theorem t214285_ok : checkTreeNode 11 72 14 [1,4,12,9,0,7,3,13,6,2] [11] [] t214285 = true := by
  decide +kernel
def t214284 : CertTree := (.branch false t223377 [(7,t223378)])
theorem t214284_ok : checkTreeNode 11 72 14 [1,4,12,9,13,7,3,0,6,2] [11] [] t214284 = true := by
  dsimp only [t214284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223377_ok,t223378_ok]
  decide +kernel
def t214283 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214283_ok : checkTreeNode 11 72 14 [1,4,12,9,0,7,3,0,6,2] [13,11] [] t214283 = true := by
  decide +kernel
def t214282 : CertTree := (.advance 0 3 t223376)
theorem t214282_ok : checkTreeNode 11 72 14 [1,4,9,11,12,7,3,0,6,2] [] [] t214282 = true := by
  dsimp only [t214282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223376_ok]
  decide +kernel
def t214281 : CertTree := (.conflictDup 4 7 7 9)
theorem t214281_ok : checkTreeNode 11 72 14 [1,4,0,10,7,9,3,13,6,2] [11] [] t214281 = true := by
  decide +kernel
def t214280 : CertTree := (.conflictDup 1 3 3 5)
theorem t214280_ok : checkTreeNode 11 72 14 [1,4,13,10,7,9,3,0,6,2] [11] [] t214280 = true := by
  decide +kernel
def t214279 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214279_ok : checkTreeNode 11 72 14 [1,4,0,10,7,9,3,0,6,2] [13,11] [] t214279 = true := by
  decide +kernel
def t214278 : CertTree := (.conflictDup 2 4 7 10)
theorem t214278_ok : checkTreeNode 11 72 14 [1,4,10,11,7,9,3,13,6,2] [] [] t214278 = true := by
  decide +kernel
def t214277 : CertTree := (.advance 1 3 t223375)
theorem t214277_ok : checkTreeNode 11 72 14 [1,4,10,11,7,9,3,0,6,2] [13] [] t214277 = true := by
  dsimp only [t214277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223375_ok]
  decide +kernel
def t214276 : CertTree := (.conflictDup 4 7 7 9)
theorem t214276_ok : checkTreeNode 11 72 14 [1,4,0,11,7,9,3,13,6,2] [10] [] t214276 = true := by
  decide +kernel
def t214275 : CertTree := (.conflictDup 0 3 3 5)
theorem t214275_ok : checkTreeNode 11 72 14 [1,4,13,11,7,9,3,0,6,2] [10] [] t214275 = true := by
  decide +kernel
def t214274 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214274_ok : checkTreeNode 11 72 14 [1,4,0,11,7,9,3,0,6,2] [13,10] [] t214274 = true := by
  decide +kernel
def t214273 : CertTree := (.advance 0 3 t223374)
theorem t214273_ok : checkTreeNode 11 72 14 [1,4,9,11,7,12,3,0,6,2] [10] [] t214273 = true := by
  dsimp only [t214273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223374_ok]
  decide +kernel
def t214272 : CertTree := (.branch false t223372 [(7,t223373)])
theorem t214272_ok : checkTreeNode 11 72 14 [1,4,11,12,7,10,3,0,6,2] [9] [] t214272 = true := by
  dsimp only [t214272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223372_ok,t223373_ok]
  decide +kernel
def t214271 : CertTree := (.conflictDup 4 6 7 9)
theorem t214271_ok : checkTreeNode 11 72 14 [1,4,0,7,10,9,3,13,6,2] [11] [] t214271 = true := by
  decide +kernel
def t214270 : CertTree := (.conflictDup 1 3 3 5)
theorem t214270_ok : checkTreeNode 11 72 14 [1,4,13,7,10,9,3,0,6,2] [11] [] t214270 = true := by
  decide +kernel
def t214269 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214269_ok : checkTreeNode 11 72 14 [1,4,0,7,10,9,3,0,6,2] [13,11] [] t214269 = true := by
  decide +kernel
def t214268 : CertTree := (.conflictDup 1 4 7 10)
theorem t214268_ok : checkTreeNode 11 72 14 [1,4,10,7,11,9,3,13,6,2] [] [] t214268 = true := by
  decide +kernel
def t214267 : CertTree := (.advance 1 3 t223371)
theorem t214267_ok : checkTreeNode 11 72 14 [1,4,10,7,11,9,3,0,6,2] [13] [] t214267 = true := by
  dsimp only [t214267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223371_ok]
  decide +kernel
def t214266 : CertTree := (.conflictDup 1 4 7 10)
theorem t214266_ok : checkTreeNode 11 72 14 [1,4,10,7,0,9,3,13,6,2] [11] [] t214266 = true := by
  decide +kernel
def t214265 : CertTree := (.conflictDup 0 4 4 6)
theorem t214265_ok : checkTreeNode 11 72 14 [1,4,10,7,13,9,3,0,6,2] [11] [] t214265 = true := by
  decide +kernel
def t214264 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214264_ok : checkTreeNode 11 72 14 [1,4,10,7,0,9,3,0,6,2] [13,11] [] t214264 = true := by
  decide +kernel
def t214263 : CertTree := (.branch false t223369 [(2,t223370)])
theorem t214263_ok : checkTreeNode 11 72 14 [1,4,0,7,11,9,3,13,6,2] [10] [] t214263 = true := by
  dsimp only [t214263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223369_ok,t223370_ok]
  decide +kernel
def t214262 : CertTree := (.conflictDup 2 4 4 6)
theorem t214262_ok : checkTreeNode 11 72 14 [1,4,13,7,11,9,3,0,6,2] [10] [] t214262 = true := by
  decide +kernel
def t214261 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214261_ok : checkTreeNode 11 72 14 [1,4,0,7,11,9,3,0,6,2] [13,10] [] t214261 = true := by
  decide +kernel
def t214260 : CertTree := (.conflictDup 1 4 6 9)
theorem t214260_ok : checkTreeNode 11 72 14 [1,4,11,7,0,9,3,13,6,2] [10] [] t214260 = true := by
  decide +kernel
def t214259 : CertTree := (.conflictDup 1 4 4 6)
theorem t214259_ok : checkTreeNode 11 72 14 [1,4,11,7,13,9,3,0,6,2] [10] [] t214259 = true := by
  decide +kernel
def t214258 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214258_ok : checkTreeNode 11 72 14 [1,4,11,7,0,9,3,0,6,2] [13,10] [] t214258 = true := by
  decide +kernel
def t214257 : CertTree := (.branch false t223367 [(2,t223368)])
theorem t214257_ok : checkTreeNode 11 72 14 [1,4,0,7,9,10,3,12,6,2] [11] [] t214257 = true := by
  dsimp only [t214257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223367_ok,t223368_ok]
  decide +kernel
def t214256 : CertTree := (.conflictDup 1 3 7 9)
theorem t214256_ok : checkTreeNode 11 72 14 [1,4,13,7,9,12,3,11,6,2] [10] [] t214256 = true := by
  decide +kernel
def t214255 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t214255_ok : checkTreeNode 11 72 14 [1,4,0,7,9,12,3,11,6,2] [13,10] [] t214255 = true := by
  decide +kernel
def t214254 : CertTree := (.branch false t223364 [(3,t223365),(5,t223366)])
theorem t214254_ok : checkTreeNode 11 72 14 [1,4,7,0,9,0,3,10,6,2] [] [] t214254 = true := by
  dsimp only [t214254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223364_ok,t223365_ok,t223366_ok]
  decide +kernel
def t214253 : CertTree := (.branch false t223361 [(3,t223362),(7,t223363)])
theorem t214253_ok : checkTreeNode 11 72 14 [1,4,7,0,9,10,3,0,6,2] [] [] t214253 = true := by
  dsimp only [t214253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223361_ok,t223362_ok,t223363_ok]
  decide +kernel
def t214252 : CertTree := (.conflictDup 1 4 7 10)
theorem t214252_ok : checkTreeNode 11 72 14 [1,4,7,10,9,0,3,13,6,2] [] [] t214252 = true := by
  decide +kernel
def t214251 : CertTree := (.conflictDup 0 4 4 6)
theorem t214251_ok : checkTreeNode 11 72 14 [1,4,7,10,9,13,3,0,6,2] [] [] t214251 = true := by
  decide +kernel
def t214250 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214250_ok : checkTreeNode 11 72 14 [1,4,7,10,9,0,3,0,6,2] [13] [] t214250 = true := by
  decide +kernel
def t214249 : CertTree := (.branch false t223358 [(4,t223359),(7,t223360)])
theorem t214249_ok : checkTreeNode 11 72 14 [1,4,7,9,0,10,3,0,6,2] [] [] t214249 = true := by
  dsimp only [t214249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223358_ok,t223359_ok,t223360_ok]
  decide +kernel
def t214248 : CertTree := (.conflictDup 0 4 7 10)
theorem t214248_ok : checkTreeNode 11 72 14 [1,4,7,9,10,0,3,13,6,2] [] [] t214248 = true := by
  decide +kernel
def t214247 : CertTree := (.conflictDup 2 4 5 7)
theorem t214247_ok : checkTreeNode 11 72 14 [1,4,7,9,10,13,3,0,6,2] [] [] t214247 = true := by
  decide +kernel
def t214246 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214246_ok : checkTreeNode 11 72 14 [1,4,7,9,10,0,3,0,6,2] [13] [] t214246 = true := by
  decide +kernel
def t195967 : CertTree := (.conflictDup 5 7 7 10)
theorem t195967_ok : checkTreeNode 11 72 13 [1,4,0,11,9,12,3,7,6,2] [] [] t195967 = true := by
  decide +kernel
def t195966 : CertTree := (.conflictDup 1 3 6 9)
theorem t195966_ok : checkTreeNode 11 72 13 [1,4,12,11,9,0,3,7,6,2] [] [] t195966 = true := by
  decide +kernel
def t195965 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t195965_ok : checkTreeNode 11 72 13 [1,4,0,11,9,0,3,7,6,2] [12] [] t195965 = true := by
  decide +kernel
def t195964 : CertTree := (.conflictDup 5 7 7 10)
theorem t195964_ok : checkTreeNode 11 72 13 [1,4,0,9,11,12,3,7,6,2] [] [] t195964 = true := by
  decide +kernel
def t195963 : CertTree := (.conflictDup 1 3 6 9)
theorem t195963_ok : checkTreeNode 11 72 13 [1,4,12,9,11,0,3,7,6,2] [] [] t195963 = true := by
  decide +kernel
def t195962 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t195962_ok : checkTreeNode 11 72 13 [1,4,0,9,11,0,3,7,6,2] [12] [] t195962 = true := by
  decide +kernel
def t195961 : CertTree := (.branch false t214303 [(2,t214304),(4,t214305)])
theorem t195961_ok : checkTreeNode 11 72 13 [1,4,0,11,0,7,3,9,6,2] [] [] t195961 = true := by
  dsimp only [t195961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214303_ok,t214304_ok,t214305_ok]
  decide +kernel
def t195960 : CertTree := (.conflictDup 3 5 7 10)
theorem t195960_ok : checkTreeNode 11 72 13 [1,4,0,11,9,7,3,12,6,2] [] [] t195960 = true := by
  decide +kernel
def t195959 : CertTree := (.conflictDup 1 3 4 6)
theorem t195959_ok : checkTreeNode 11 72 13 [1,4,12,11,9,7,3,0,6,2] [] [] t195959 = true := by
  decide +kernel
def t195958 : CertTree := (.branch false t214300 [(2,t214301),(7,t214302)])
theorem t195958_ok : checkTreeNode 11 72 13 [1,4,0,11,9,7,3,0,6,2] [12] [] t195958 = true := by
  dsimp only [t195958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214300_ok,t214301_ok,t214302_ok]
  decide +kernel
def t195957 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t195957_ok : checkTreeNode 11 72 13 [1,4,0,0,9,7,3,12,6,2] [11] [] t195957 = true := by
  decide +kernel
def t195956 : CertTree := (.branch false t214297 [(2,t214298),(7,t214299)])
theorem t195956_ok : checkTreeNode 11 72 13 [1,4,0,12,9,7,3,0,6,2] [11] [] t195956 = true := by
  dsimp only [t195956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214297_ok,t214298_ok,t214299_ok]
  decide +kernel
def t195955 : CertTree := (.conflictDup 1 3 4 6)
theorem t195955_ok : checkTreeNode 11 72 13 [1,4,12,0,9,7,3,0,6,2] [11] [] t195955 = true := by
  decide +kernel
def t195954 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t195954_ok : checkTreeNode 11 72 13 [1,4,0,0,9,7,3,0,6,2] [12,11] [] t195954 = true := by
  decide +kernel
def t195953 : CertTree := (.conflictDup 4 6 7 10)
theorem t195953_ok : checkTreeNode 11 72 13 [1,4,0,9,12,7,3,11,6,2] [] [] t195953 = true := by
  decide +kernel
def t195952 : CertTree := (.conflictDup 0 3 7 9)
theorem t195952_ok : checkTreeNode 11 72 13 [1,4,12,9,0,7,3,11,6,2] [] [] t195952 = true := by
  decide +kernel
def t195951 : CertTree := (.dual 9998 [(256,p 0x2639482c518820c2),(1026,p 0x1e31482c418820c2),(256,p 0x1e29481c318818c2),(257,p 0x294a)] [])
theorem t195951_ok : checkTreeNode 11 72 13 [1,4,0,9,0,7,3,11,6,2] [12] [] t195951 = true := by
  decide +kernel
def t195950 : CertTree := (.conflictDup 3 5 7 10)
theorem t195950_ok : checkTreeNode 11 72 13 [1,4,0,9,11,7,3,12,6,2] [] [] t195950 = true := by
  decide +kernel
def t195949 : CertTree := (.conflictDup 2 4 4 7)
theorem t195949_ok : checkTreeNode 11 72 13 [1,4,12,9,11,7,3,0,6,2] [] [] t195949 = true := by
  decide +kernel
def t195948 : CertTree := (.branch false t214294 [(2,t214295),(7,t214296)])
theorem t195948_ok : checkTreeNode 11 72 13 [1,4,0,9,11,7,3,0,6,2] [12] [] t195948 = true := by
  dsimp only [t195948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214294_ok,t214295_ok,t214296_ok]
  decide +kernel
def t195947 : CertTree := (.conflictDup 2 4 7 10)
theorem t195947_ok : checkTreeNode 11 72 13 [1,4,11,9,0,7,3,12,6,2] [] [] t195947 = true := by
  decide +kernel
def t195946 : CertTree := (.branch false t214292 [(7,t214293)])
theorem t195946_ok : checkTreeNode 11 72 13 [1,4,11,9,12,7,3,0,6,2] [] [] t195946 = true := by
  dsimp only [t195946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214292_ok,t214293_ok]
  decide +kernel
def t195945 : CertTree := (.branch false t214289 [(4,t214290),(7,t214291)])
theorem t195945_ok : checkTreeNode 11 72 13 [1,4,11,9,0,7,3,0,6,2] [12] [] t195945 = true := by
  dsimp only [t195945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214289_ok,t214290_ok,t214291_ok]
  decide +kernel
def t195944 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t195944_ok : checkTreeNode 11 72 13 [1,4,0,9,0,7,3,12,6,2] [11] [] t195944 = true := by
  decide +kernel
def t195943 : CertTree := (.branch false t214286 [(2,t214287),(7,t214288)])
theorem t195943_ok : checkTreeNode 11 72 13 [1,4,0,9,12,7,3,0,6,2] [11] [] t195943 = true := by
  dsimp only [t195943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214286_ok,t214287_ok,t214288_ok]
  decide +kernel
def t195942 : CertTree := (.branch false t214283 [(4,t214284),(7,t214285)])
theorem t195942_ok : checkTreeNode 11 72 13 [1,4,12,9,0,7,3,0,6,2] [11] [] t195942 = true := by
  dsimp only [t195942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214283_ok,t214284_ok,t214285_ok]
  decide +kernel
def t195941 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t195941_ok : checkTreeNode 11 72 13 [1,4,0,9,0,7,3,0,6,2] [12,11] [] t195941 = true := by
  decide +kernel
def t195940 : CertTree := (.conflictDup 4 6 7 9)
theorem t195940_ok : checkTreeNode 11 72 13 [1,4,9,0,11,7,3,12,6,2] [] [] t195940 = true := by
  decide +kernel
def t195939 : CertTree := (.conflictDup 2 4 4 7)
theorem t195939_ok : checkTreeNode 11 72 13 [1,4,9,12,11,7,3,0,6,2] [] [] t195939 = true := by
  decide +kernel
def t195938 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t195938_ok : checkTreeNode 11 72 13 [1,4,9,0,11,7,3,0,6,2] [12] [] t195938 = true := by
  decide +kernel
def t195937 : CertTree := (.conflictDup 2 4 7 10)
theorem t195937_ok : checkTreeNode 11 72 13 [1,4,9,11,0,7,3,12,6,2] [] [] t195937 = true := by
  decide +kernel
def t195936 : CertTree := (.advance 1 3 t214282)
theorem t195936_ok : checkTreeNode 11 72 13 [1,4,9,11,12,7,3,0,6,2] [] [] t195936 = true := by
  dsimp only [t195936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214282_ok]
  decide +kernel
def t195935 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t195935_ok : checkTreeNode 11 72 13 [1,4,9,11,0,7,3,0,6,2] [12] [] t195935 = true := by
  decide +kernel
def t195934 : CertTree := (.branch false t214279 [(2,t214280),(7,t214281)])
theorem t195934_ok : checkTreeNode 11 72 13 [1,4,0,10,7,9,3,0,6,2] [11] [] t195934 = true := by
  dsimp only [t195934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214279_ok,t214280_ok,t214281_ok]
  decide +kernel
def t195933 : CertTree := (.branch false t214277 [(7,t214278)])
theorem t195933_ok : checkTreeNode 11 72 13 [1,4,10,11,7,9,3,0,6,2] [] [] t195933 = true := by
  dsimp only [t195933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214277_ok,t214278_ok]
  decide +kernel
def t195932 : CertTree := (.branch false t214274 [(2,t214275),(7,t214276)])
theorem t195932_ok : checkTreeNode 11 72 13 [1,4,0,11,7,9,3,0,6,2] [10] [] t195932 = true := by
  dsimp only [t195932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214274_ok,t214275_ok,t214276_ok]
  decide +kernel
def t195931 : CertTree := (.conflictDup 4 7 7 10)
theorem t195931_ok : checkTreeNode 11 72 13 [1,4,0,9,7,10,3,12,6,2] [11] [] t195931 = true := by
  decide +kernel
def t195930 : CertTree := (.conflictDup 0 3 4 6)
theorem t195930_ok : checkTreeNode 11 72 13 [1,4,12,9,7,10,3,0,6,2] [11] [] t195930 = true := by
  decide +kernel
def t195929 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195929_ok : checkTreeNode 11 72 13 [1,4,0,9,7,10,3,0,6,2] [12,11] [] t195929 = true := by
  decide +kernel
def t195928 : CertTree := (.conflictDup 1 4 6 10)
theorem t195928_ok : checkTreeNode 11 72 13 [1,4,10,9,7,0,3,12,6,2] [11] [] t195928 = true := by
  decide +kernel
def t195927 : CertTree := (.conflictDup 0 3 5 7)
theorem t195927_ok : checkTreeNode 11 72 13 [1,4,10,9,7,12,3,0,6,2] [11] [] t195927 = true := by
  decide +kernel
def t195926 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195926_ok : checkTreeNode 11 72 13 [1,4,10,9,7,0,3,0,6,2] [12,11] [] t195926 = true := by
  decide +kernel
def t195925 : CertTree := (.conflictDup 4 6 7 9)
theorem t195925_ok : checkTreeNode 11 72 13 [1,4,0,9,7,11,3,12,6,2] [10] [] t195925 = true := by
  decide +kernel
def t195924 : CertTree := (.conflictDup 2 4 4 7)
theorem t195924_ok : checkTreeNode 11 72 13 [1,4,12,9,7,11,3,0,6,2] [10] [] t195924 = true := by
  decide +kernel
def t195923 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195923_ok : checkTreeNode 11 72 13 [1,4,0,9,7,11,3,0,6,2] [12,10] [] t195923 = true := by
  decide +kernel
def t195922 : CertTree := (.conflictDup 1 4 6 10)
theorem t195922_ok : checkTreeNode 11 72 13 [1,4,9,10,7,0,3,12,6,2] [11] [] t195922 = true := by
  decide +kernel
def t195921 : CertTree := (.conflictDup 2 4 4 6)
theorem t195921_ok : checkTreeNode 11 72 13 [1,4,9,10,7,12,3,0,6,2] [11] [] t195921 = true := by
  decide +kernel
def t195920 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195920_ok : checkTreeNode 11 72 13 [1,4,9,10,7,0,3,0,6,2] [12,11] [] t195920 = true := by
  decide +kernel
def t195919 : CertTree := (.conflictDup 2 4 7 10)
theorem t195919_ok : checkTreeNode 11 72 13 [1,4,9,11,7,0,3,12,6,2] [10] [] t195919 = true := by
  decide +kernel
def t195918 : CertTree := (.advance 1 3 t214273)
theorem t195918_ok : checkTreeNode 11 72 13 [1,4,9,11,7,12,3,0,6,2] [10] [] t195918 = true := by
  dsimp only [t195918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214273_ok]
  decide +kernel
def t195917 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195917_ok : checkTreeNode 11 72 13 [1,4,9,11,7,0,3,0,6,2] [12,10] [] t195917 = true := by
  decide +kernel
def t195916 : CertTree := (.conflictDup 4 7 7 10)
theorem t195916_ok : checkTreeNode 11 72 13 [1,4,0,11,7,10,3,12,6,2] [9] [] t195916 = true := by
  decide +kernel
def t195915 : CertTree := (.conflictDup 0 3 4 6)
theorem t195915_ok : checkTreeNode 11 72 13 [1,4,12,11,7,10,3,0,6,2] [9] [] t195915 = true := by
  decide +kernel
def t195914 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195914_ok : checkTreeNode 11 72 13 [1,4,0,11,7,10,3,0,6,2] [12,9] [] t195914 = true := by
  decide +kernel
def t195913 : CertTree := (.conflictDup 4 7 7 10)
theorem t195913_ok : checkTreeNode 11 72 13 [1,4,11,0,7,10,3,12,6,2] [9] [] t195913 = true := by
  decide +kernel
def t195912 : CertTree := (.advance 5 7 t214272)
theorem t195912_ok : checkTreeNode 11 72 13 [1,4,11,12,7,10,3,0,6,2] [9] [] t195912 = true := by
  dsimp only [t195912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214272_ok]
  decide +kernel
def t195911 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t195911_ok : checkTreeNode 11 72 13 [1,4,11,0,7,10,3,0,6,2] [12,9] [] t195911 = true := by
  decide +kernel
def t195910 : CertTree := (.conflictDup 4 6 7 9)
theorem t195910_ok : checkTreeNode 11 72 13 [1,4,0,10,7,11,3,12,6,2] [9] [] t195910 = true := by
  decide +kernel
def t195909 : CertTree := (.conflictDup 0 3 3 5)
theorem t195909_ok : checkTreeNode 11 72 13 [1,4,12,10,7,11,3,0,6,2] [9] [] t195909 = true := by
  decide +kernel
def t195908 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195908_ok : checkTreeNode 11 72 13 [1,4,0,10,7,11,3,0,6,2] [12,9] [] t195908 = true := by
  decide +kernel
def t195907 : CertTree := (.conflictDup 2 4 6 9)
theorem t195907_ok : checkTreeNode 11 72 13 [1,4,11,10,7,0,3,12,6,2] [9] [] t195907 = true := by
  decide +kernel
def t195906 : CertTree := (.conflictDup 1 3 5 7)
theorem t195906_ok : checkTreeNode 11 72 13 [1,4,11,10,7,12,3,0,6,2] [9] [] t195906 = true := by
  decide +kernel
def t195905 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195905_ok : checkTreeNode 11 72 13 [1,4,11,10,7,0,3,0,6,2] [12,9] [] t195905 = true := by
  decide +kernel
def t195904 : CertTree := (.conflictDup 3 5 7 9)
theorem t195904_ok : checkTreeNode 11 72 13 [1,4,10,11,7,0,3,12,6,2] [9] [] t195904 = true := by
  decide +kernel
def t195903 : CertTree := (.conflictDup 0 3 5 7)
theorem t195903_ok : checkTreeNode 11 72 13 [1,4,10,11,7,12,3,0,6,2] [9] [] t195903 = true := by
  decide +kernel
def t195902 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195902_ok : checkTreeNode 11 72 13 [1,4,10,11,7,0,3,0,6,2] [12,9] [] t195902 = true := by
  decide +kernel
def t195901 : CertTree := (.branch false t214269 [(2,t214270),(7,t214271)])
theorem t195901_ok : checkTreeNode 11 72 13 [1,4,0,7,10,9,3,0,6,2] [11] [] t195901 = true := by
  dsimp only [t195901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214269_ok,t214270_ok,t214271_ok]
  decide +kernel
def t195900 : CertTree := (.branch false t214267 [(7,t214268)])
theorem t195900_ok : checkTreeNode 11 72 13 [1,4,10,7,11,9,3,0,6,2] [] [] t195900 = true := by
  dsimp only [t195900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214267_ok,t214268_ok]
  decide +kernel
def t195899 : CertTree := (.branch false t214264 [(4,t214265),(7,t214266)])
theorem t195899_ok : checkTreeNode 11 72 13 [1,4,10,7,0,9,3,0,6,2] [11] [] t195899 = true := by
  dsimp only [t195899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214264_ok,t214265_ok,t214266_ok]
  decide +kernel
def t195898 : CertTree := (.branch false t214261 [(2,t214262),(7,t214263)])
theorem t195898_ok : checkTreeNode 11 72 13 [1,4,0,7,11,9,3,0,6,2] [10] [] t195898 = true := by
  dsimp only [t195898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214261_ok,t214262_ok,t214263_ok]
  decide +kernel
def t195897 : CertTree := (.branch false t214258 [(4,t214259),(7,t214260)])
theorem t195897_ok : checkTreeNode 11 72 13 [1,4,11,7,0,9,3,0,6,2] [10] [] t195897 = true := by
  dsimp only [t195897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214258_ok,t214259_ok,t214260_ok]
  decide +kernel
def t195896 : CertTree := (.advance 5 7 t214257)
theorem t195896_ok : checkTreeNode 11 72 13 [1,4,0,7,9,10,3,12,6,2] [11] [] t195896 = true := by
  dsimp only [t195896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214257_ok]
  decide +kernel
def t195895 : CertTree := (.conflictDup 2 4 4 6)
theorem t195895_ok : checkTreeNode 11 72 13 [1,4,12,7,9,10,3,0,6,2] [11] [] t195895 = true := by
  decide +kernel
def t195894 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195894_ok : checkTreeNode 11 72 13 [1,4,0,7,9,10,3,0,6,2] [12,11] [] t195894 = true := by
  decide +kernel
def t195893 : CertTree := (.branch false t214255 [(2,t214256)])
theorem t195893_ok : checkTreeNode 11 72 13 [1,4,0,7,9,12,3,11,6,2] [10] [] t195893 = true := by
  dsimp only [t195893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214255_ok,t214256_ok]
  decide +kernel
def t195892 : CertTree := (.conflictDup 2 4 7 10)
theorem t195892_ok : checkTreeNode 11 72 13 [1,4,12,7,9,0,3,11,6,2] [10] [] t195892 = true := by
  decide +kernel
def t195891 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195891_ok : checkTreeNode 11 72 13 [1,4,0,7,9,0,3,11,6,2] [12,10] [] t195891 = true := by
  decide +kernel
def t195890 : CertTree := (.conflictDup 4 6 7 10)
theorem t195890_ok : checkTreeNode 11 72 13 [1,4,0,7,9,11,3,12,6,2] [10] [] t195890 = true := by
  decide +kernel
def t195889 : CertTree := (.conflictDup 1 4 4 7)
theorem t195889_ok : checkTreeNode 11 72 13 [1,4,12,7,9,11,3,0,6,2] [10] [] t195889 = true := by
  decide +kernel
def t195888 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195888_ok : checkTreeNode 11 72 13 [1,4,0,7,9,11,3,0,6,2] [12,10] [] t195888 = true := by
  decide +kernel
def t195887 : CertTree := (.conflictDup 3 5 7 9)
theorem t195887_ok : checkTreeNode 11 72 13 [1,4,0,7,11,10,3,12,6,2] [9] [] t195887 = true := by
  decide +kernel
def t195886 : CertTree := (.conflictDup 0 4 4 7)
theorem t195886_ok : checkTreeNode 11 72 13 [1,4,12,7,11,10,3,0,6,2] [9] [] t195886 = true := by
  decide +kernel
def t195885 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195885_ok : checkTreeNode 11 72 13 [1,4,0,7,11,10,3,0,6,2] [12,9] [] t195885 = true := by
  decide +kernel
def t195884 : CertTree := (.conflictDup 2 4 7 9)
theorem t195884_ok : checkTreeNode 11 72 13 [1,4,11,7,0,10,3,12,6,2] [9] [] t195884 = true := by
  decide +kernel
def t195883 : CertTree := (.conflictDup 1 4 4 6)
theorem t195883_ok : checkTreeNode 11 72 13 [1,4,11,7,12,10,3,0,6,2] [9] [] t195883 = true := by
  decide +kernel
def t195882 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t195882_ok : checkTreeNode 11 72 13 [1,4,11,7,0,10,3,0,6,2] [12,9] [] t195882 = true := by
  decide +kernel
def t195881 : CertTree := (.conflictDup 4 6 6 9)
theorem t195881_ok : checkTreeNode 11 72 13 [1,4,0,7,10,11,3,12,6,2] [9] [] t195881 = true := by
  decide +kernel
def t195880 : CertTree := (.conflictDup 0 4 4 7)
theorem t195880_ok : checkTreeNode 11 72 13 [1,4,12,7,10,11,3,0,6,2] [9] [] t195880 = true := by
  decide +kernel
def t195879 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195879_ok : checkTreeNode 11 72 13 [1,4,0,7,10,11,3,0,6,2] [12,9] [] t195879 = true := by
  decide +kernel
def t195878 : CertTree := (.conflictDup 2 4 7 9)
theorem t195878_ok : checkTreeNode 11 72 13 [1,4,11,7,10,0,3,12,6,2] [9] [] t195878 = true := by
  decide +kernel
def t195877 : CertTree := (.conflictDup 1 3 5 7)
theorem t195877_ok : checkTreeNode 11 72 13 [1,4,11,7,10,12,3,0,6,2] [9] [] t195877 = true := by
  decide +kernel
def t195876 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195876_ok : checkTreeNode 11 72 13 [1,4,11,7,10,0,3,0,6,2] [12,9] [] t195876 = true := by
  decide +kernel
def t195875 : CertTree := (.advance 6 8 t214254)
theorem t195875_ok : checkTreeNode 11 72 13 [1,4,7,0,9,0,3,10,6,2] [] [] t195875 = true := by
  dsimp only [t195875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214254_ok]
  decide +kernel
def t195874 : CertTree := (.advance 5 7 t214253)
theorem t195874_ok : checkTreeNode 11 72 13 [1,4,7,0,9,10,3,0,6,2] [] [] t195874 = true := by
  dsimp only [t195874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214253_ok]
  decide +kernel
def t195873 : CertTree := (.branch false t214250 [(5,t214251),(7,t214252)])
theorem t195873_ok : checkTreeNode 11 72 13 [1,4,7,10,9,0,3,0,6,2] [] [] t195873 = true := by
  dsimp only [t195873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214250_ok,t214251_ok,t214252_ok]
  decide +kernel
def t195872 : CertTree := (.advance 5 7 t214249)
theorem t195872_ok : checkTreeNode 11 72 13 [1,4,7,9,0,10,3,0,6,2] [] [] t195872 = true := by
  dsimp only [t195872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214249_ok]
  decide +kernel
def t195871 : CertTree := (.branch false t214246 [(5,t214247),(7,t214248)])
theorem t195871_ok : checkTreeNode 11 72 13 [1,4,7,9,10,0,3,0,6,2] [] [] t195871 = true := by
  dsimp only [t195871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214246_ok,t214247_ok,t214248_ok]
  decide +kernel
def t167281 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x1618c6),(1,p 0x1218c6)] [])
theorem t167281_ok : checkTreeNode 11 72 12 [1,4,0,0,9,11,3,7,6,2] [] [] t167281 = true := by
  decide +kernel
def t167280 : CertTree := (.branch false t195965 [(2,t195966),(5,t195967)])
theorem t167280_ok : checkTreeNode 11 72 12 [1,4,0,11,9,0,3,7,6,2] [] [] t167280 = true := by
  dsimp only [t167280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195965_ok,t195966_ok,t195967_ok]
  decide +kernel
def t167279 : CertTree := (.conflictDup 1 3 7 10)
theorem t167279_ok : checkTreeNode 11 72 12 [1,4,11,0,9,0,3,7,6,2] [] [] t167279 = true := by
  decide +kernel
def t167278 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t167278_ok : checkTreeNode 11 72 12 [1,4,0,0,9,0,3,7,6,2] [11] [] t167278 = true := by
  decide +kernel
def t167277 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t167277_ok : checkTreeNode 11 72 12 [1,4,0,9,0,11,3,7,6,2] [] [] t167277 = true := by
  decide +kernel
def t167276 : CertTree := (.branch false t195962 [(2,t195963),(5,t195964)])
theorem t167276_ok : checkTreeNode 11 72 12 [1,4,0,9,11,0,3,7,6,2] [] [] t167276 = true := by
  dsimp only [t167276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195962_ok,t195963_ok,t195964_ok]
  decide +kernel
def t167275 : CertTree := (.conflictDup 1 3 7 10)
theorem t167275_ok : checkTreeNode 11 72 12 [1,4,11,9,0,0,3,7,6,2] [] [] t167275 = true := by
  decide +kernel
def t167274 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t167274_ok : checkTreeNode 11 72 12 [1,4,0,9,0,0,3,7,6,2] [11] [] t167274 = true := by
  decide +kernel
def t167273 : CertTree := (.conflictDup 4 6 6 9)
theorem t167273_ok : checkTreeNode 11 72 12 [1,4,0,0,11,7,3,9,6,2] [] [] t167273 = true := by
  decide +kernel
def t167272 : CertTree := (.advance 6 8 t195961)
theorem t167272_ok : checkTreeNode 11 72 12 [1,4,0,11,0,7,3,9,6,2] [] [] t167272 = true := by
  dsimp only [t167272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195961_ok]
  decide +kernel
def t167271 : CertTree := (.conflictDup 1 3 7 9)
theorem t167271_ok : checkTreeNode 11 72 12 [1,4,11,0,0,7,3,9,6,2] [] [] t167271 = true := by
  decide +kernel
def t167270 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t167270_ok : checkTreeNode 11 72 12 [1,4,0,0,0,7,3,9,6,2] [11] [] t167270 = true := by
  decide +kernel
def t167269 : CertTree := (.conflictDup 4 7 7 10)
theorem t167269_ok : checkTreeNode 11 72 12 [1,4,0,0,9,7,3,11,6,2] [] [] t167269 = true := by
  decide +kernel
def t167268 : CertTree := (.branch false t195958 [(2,t195959),(7,t195960)])
theorem t167268_ok : checkTreeNode 11 72 12 [1,4,0,11,9,7,3,0,6,2] [] [] t167268 = true := by
  dsimp only [t167268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195958_ok,t195959_ok,t195960_ok]
  decide +kernel
def t167267 : CertTree := (.conflictDup 0 3 4 6)
theorem t167267_ok : checkTreeNode 11 72 12 [1,4,11,0,9,7,3,0,6,2] [] [] t167267 = true := by
  decide +kernel
def t167266 : CertTree := (.branch false t195954 [(2,t195955),(3,t195956),(7,t195957)])
theorem t167266_ok : checkTreeNode 11 72 12 [1,4,0,0,9,7,3,0,6,2] [11] [] t167266 = true := by
  dsimp only [t167266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195954_ok,t195955_ok,t195956_ok,t195957_ok]
  decide +kernel
def t167265 : CertTree := (.branch false t195951 [(2,t195952),(4,t195953)])
theorem t167265_ok : checkTreeNode 11 72 12 [1,4,0,9,0,7,3,11,6,2] [] [] t167265 = true := by
  dsimp only [t167265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195951_ok,t195952_ok,t195953_ok]
  decide +kernel
def t167264 : CertTree := (.branch false t195948 [(2,t195949),(7,t195950)])
theorem t167264_ok : checkTreeNode 11 72 12 [1,4,0,9,11,7,3,0,6,2] [] [] t167264 = true := by
  dsimp only [t167264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195948_ok,t195949_ok,t195950_ok]
  decide +kernel
def t167263 : CertTree := (.branch false t195945 [(4,t195946),(7,t195947)])
theorem t167263_ok : checkTreeNode 11 72 12 [1,4,11,9,0,7,3,0,6,2] [] [] t167263 = true := by
  dsimp only [t167263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195945_ok,t195946_ok,t195947_ok]
  decide +kernel
def t167262 : CertTree := (.branch false t195941 [(2,t195942),(4,t195943),(7,t195944)])
theorem t167262_ok : checkTreeNode 11 72 12 [1,4,0,9,0,7,3,0,6,2] [11] [] t167262 = true := by
  dsimp only [t167262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195941_ok,t195942_ok,t195943_ok,t195944_ok]
  decide +kernel
def t167261 : CertTree := (.conflictDup 0 3 6 8)
theorem t167261_ok : checkTreeNode 11 72 12 [1,4,9,0,0,7,3,11,6,2] [] [] t167261 = true := by
  decide +kernel
def t167260 : CertTree := (.branch false t195938 [(3,t195939),(7,t195940)])
theorem t167260_ok : checkTreeNode 11 72 12 [1,4,9,0,11,7,3,0,6,2] [] [] t167260 = true := by
  dsimp only [t167260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195938_ok,t195939_ok,t195940_ok]
  decide +kernel
def t167259 : CertTree := (.branch false t195935 [(4,t195936),(7,t195937)])
theorem t167259_ok : checkTreeNode 11 72 12 [1,4,9,11,0,7,3,0,6,2] [] [] t167259 = true := by
  dsimp only [t167259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195935_ok,t195936_ok,t195937_ok]
  decide +kernel
def t167258 : CertTree := (.dual 2 [(1,p 0x1121071a2108)] [])
theorem t167258_ok : checkTreeNode 11 72 12 [1,4,9,0,0,7,3,0,6,2] [11] [] t167258 = true := by
  decide +kernel
def t167257 : CertTree := (.conflictDup 4 7 7 10)
theorem t167257_ok : checkTreeNode 11 72 12 [1,4,0,10,7,9,3,11,6,2] [] [] t167257 = true := by
  decide +kernel
def t167256 : CertTree := (.conflictDup 0 3 4 6)
theorem t167256_ok : checkTreeNode 11 72 12 [1,4,11,10,7,9,3,0,6,2] [] [] t167256 = true := by
  decide +kernel
def t167255 : CertTree := (.advance 5 7 t195934)
theorem t167255_ok : checkTreeNode 11 72 12 [1,4,0,10,7,9,3,0,6,2] [11] [] t167255 = true := by
  dsimp only [t167255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195934_ok]
  decide +kernel
def t167254 : CertTree := (.conflictDup 4 7 7 10)
theorem t167254_ok : checkTreeNode 11 72 12 [1,4,10,0,7,9,3,11,6,2] [] [] t167254 = true := by
  decide +kernel
def t167253 : CertTree := (.advance 5 7 t195933)
theorem t167253_ok : checkTreeNode 11 72 12 [1,4,10,11,7,9,3,0,6,2] [] [] t167253 = true := by
  dsimp only [t167253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195933_ok]
  decide +kernel
def t167252 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t167252_ok : checkTreeNode 11 72 12 [1,4,10,0,7,9,3,0,6,2] [11] [] t167252 = true := by
  decide +kernel
def t167251 : CertTree := (.conflictDup 4 7 7 10)
theorem t167251_ok : checkTreeNode 11 72 12 [1,4,0,0,7,9,3,11,6,2] [10] [] t167251 = true := by
  decide +kernel
def t167250 : CertTree := (.advance 5 7 t195932)
theorem t167250_ok : checkTreeNode 11 72 12 [1,4,0,11,7,9,3,0,6,2] [10] [] t167250 = true := by
  dsimp only [t167250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195932_ok]
  decide +kernel
def t167249 : CertTree := (.conflictDup 0 3 4 6)
theorem t167249_ok : checkTreeNode 11 72 12 [1,4,11,0,7,9,3,0,6,2] [10] [] t167249 = true := by
  decide +kernel
def t167248 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t167248_ok : checkTreeNode 11 72 12 [1,4,0,0,7,9,3,0,6,2] [11,10] [] t167248 = true := by
  decide +kernel
def t167247 : CertTree := (.conflictDup 4 6 7 9)
theorem t167247_ok : checkTreeNode 11 72 12 [1,4,0,9,7,10,3,11,6,2] [] [] t167247 = true := by
  decide +kernel
def t167246 : CertTree := (.conflictDup 2 4 4 7)
theorem t167246_ok : checkTreeNode 11 72 12 [1,4,11,9,7,10,3,0,6,2] [] [] t167246 = true := by
  decide +kernel
def t167245 : CertTree := (.branch false t195929 [(2,t195930),(7,t195931)])
theorem t167245_ok : checkTreeNode 11 72 12 [1,4,0,9,7,10,3,0,6,2] [11] [] t167245 = true := by
  dsimp only [t167245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195929_ok,t195930_ok,t195931_ok]
  decide +kernel
def t167244 : CertTree := (.conflictDup 2 4 7 10)
theorem t167244_ok : checkTreeNode 11 72 12 [1,4,10,9,7,0,3,11,6,2] [] [] t167244 = true := by
  decide +kernel
def t167243 : CertTree := (.conflictDup 1 3 5 7)
theorem t167243_ok : checkTreeNode 11 72 12 [1,4,10,9,7,11,3,0,6,2] [] [] t167243 = true := by
  decide +kernel
def t167242 : CertTree := (.branch false t195926 [(5,t195927),(7,t195928)])
theorem t167242_ok : checkTreeNode 11 72 12 [1,4,10,9,7,0,3,0,6,2] [11] [] t167242 = true := by
  dsimp only [t167242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195926_ok,t195927_ok,t195928_ok]
  decide +kernel
def t167241 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t167241_ok : checkTreeNode 11 72 12 [1,4,0,9,7,0,3,11,6,2] [10] [] t167241 = true := by
  decide +kernel
def t167240 : CertTree := (.branch false t195923 [(2,t195924),(7,t195925)])
theorem t167240_ok : checkTreeNode 11 72 12 [1,4,0,9,7,11,3,0,6,2] [10] [] t167240 = true := by
  dsimp only [t167240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195923_ok,t195924_ok,t195925_ok]
  decide +kernel
def t167239 : CertTree := (.conflictDup 0 3 3 5)
theorem t167239_ok : checkTreeNode 11 72 12 [1,4,11,9,7,0,3,0,6,2] [10] [] t167239 = true := by
  decide +kernel
def t167238 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167238_ok : checkTreeNode 11 72 12 [1,4,0,9,7,0,3,0,6,2] [11,10] [] t167238 = true := by
  decide +kernel
def t167237 : CertTree := (.conflictDup 2 4 7 10)
theorem t167237_ok : checkTreeNode 11 72 12 [1,4,9,10,7,0,3,11,6,2] [] [] t167237 = true := by
  decide +kernel
def t167236 : CertTree := (.conflictDup 0 3 5 7)
theorem t167236_ok : checkTreeNode 11 72 12 [1,4,9,10,7,11,3,0,6,2] [] [] t167236 = true := by
  decide +kernel
def t167235 : CertTree := (.branch false t195920 [(5,t195921),(7,t195922)])
theorem t167235_ok : checkTreeNode 11 72 12 [1,4,9,10,7,0,3,0,6,2] [11] [] t167235 = true := by
  dsimp only [t167235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195920_ok,t195921_ok,t195922_ok]
  decide +kernel
def t167234 : CertTree := (.conflictDup 0 3 6 8)
theorem t167234_ok : checkTreeNode 11 72 12 [1,4,9,0,7,0,3,11,6,2] [10] [] t167234 = true := by
  decide +kernel
def t167233 : CertTree := (.conflictDup 0 3 5 7)
theorem t167233_ok : checkTreeNode 11 72 12 [1,4,9,0,7,11,3,0,6,2] [10] [] t167233 = true := by
  decide +kernel
def t167232 : CertTree := (.branch false t195917 [(5,t195918),(7,t195919)])
theorem t167232_ok : checkTreeNode 11 72 12 [1,4,9,11,7,0,3,0,6,2] [10] [] t167232 = true := by
  dsimp only [t167232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195917_ok,t195918_ok,t195919_ok]
  decide +kernel
def t167231 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167231_ok : checkTreeNode 11 72 12 [1,4,9,0,7,0,3,0,6,2] [11,10] [] t167231 = true := by
  decide +kernel
def t167230 : CertTree := (.conflictDup 4 6 7 9)
theorem t167230_ok : checkTreeNode 11 72 12 [1,4,0,0,7,10,3,11,6,2] [9] [] t167230 = true := by
  decide +kernel
def t167229 : CertTree := (.branch false t195914 [(2,t195915),(7,t195916)])
theorem t167229_ok : checkTreeNode 11 72 12 [1,4,0,11,7,10,3,0,6,2] [9] [] t167229 = true := by
  dsimp only [t167229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195914_ok,t195915_ok,t195916_ok]
  decide +kernel
def t167228 : CertTree := (.branch false t195911 [(3,t195912),(7,t195913)])
theorem t167228_ok : checkTreeNode 11 72 12 [1,4,11,0,7,10,3,0,6,2] [9] [] t167228 = true := by
  dsimp only [t167228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195911_ok,t195912_ok,t195913_ok]
  decide +kernel
def t167227 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t167227_ok : checkTreeNode 11 72 12 [1,4,0,0,7,10,3,0,6,2] [11,9] [] t167227 = true := by
  decide +kernel
def t167226 : CertTree := (.conflictDup 3 5 7 9)
theorem t167226_ok : checkTreeNode 11 72 12 [1,4,0,10,7,0,3,11,6,2] [9] [] t167226 = true := by
  decide +kernel
def t167225 : CertTree := (.branch false t195908 [(2,t195909),(7,t195910)])
theorem t167225_ok : checkTreeNode 11 72 12 [1,4,0,10,7,11,3,0,6,2] [9] [] t167225 = true := by
  dsimp only [t167225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195908_ok,t195909_ok,t195910_ok]
  decide +kernel
def t167224 : CertTree := (.branch false t195905 [(5,t195906),(7,t195907)])
theorem t167224_ok : checkTreeNode 11 72 12 [1,4,11,10,7,0,3,0,6,2] [9] [] t167224 = true := by
  dsimp only [t167224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195905_ok,t195906_ok,t195907_ok]
  decide +kernel
def t167223 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167223_ok : checkTreeNode 11 72 12 [1,4,0,10,7,0,3,0,6,2] [11,9] [] t167223 = true := by
  decide +kernel
def t167222 : CertTree := (.conflictDup 1 3 6 8)
theorem t167222_ok : checkTreeNode 11 72 12 [1,4,10,0,7,0,3,11,6,2] [9] [] t167222 = true := by
  decide +kernel
def t167221 : CertTree := (.conflictDup 1 3 5 7)
theorem t167221_ok : checkTreeNode 11 72 12 [1,4,10,0,7,11,3,0,6,2] [9] [] t167221 = true := by
  decide +kernel
def t167220 : CertTree := (.branch false t195902 [(5,t195903),(7,t195904)])
theorem t167220_ok : checkTreeNode 11 72 12 [1,4,10,11,7,0,3,0,6,2] [9] [] t167220 = true := by
  dsimp only [t167220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195902_ok,t195903_ok,t195904_ok]
  decide +kernel
def t167219 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167219_ok : checkTreeNode 11 72 12 [1,4,10,0,7,0,3,0,6,2] [11,9] [] t167219 = true := by
  decide +kernel
def t167218 : CertTree := (.conflictDup 3 5 6 9)
theorem t167218_ok : checkTreeNode 11 72 12 [1,4,0,7,11,10,3,9,6,2] [] [] t167218 = true := by
  decide +kernel
def t167217 : CertTree := (.conflictDup 1 3 7 9)
theorem t167217_ok : checkTreeNode 11 72 12 [1,4,11,7,0,10,3,9,6,2] [] [] t167217 = true := by
  decide +kernel
def t167216 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t167216_ok : checkTreeNode 11 72 12 [1,4,0,7,0,10,3,9,6,2] [11] [] t167216 = true := by
  decide +kernel
def t167215 : CertTree := (.conflictDup 3 5 7 10)
theorem t167215_ok : checkTreeNode 11 72 12 [1,4,0,7,11,9,3,10,6,2] [] [] t167215 = true := by
  decide +kernel
def t167214 : CertTree := (.conflictDup 2 4 7 10)
theorem t167214_ok : checkTreeNode 11 72 12 [1,4,11,7,0,9,3,10,6,2] [] [] t167214 = true := by
  decide +kernel
def t167213 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t167213_ok : checkTreeNode 11 72 12 [1,4,0,7,0,9,3,10,6,2] [11] [] t167213 = true := by
  decide +kernel
def t167212 : CertTree := (.conflictDup 4 6 7 10)
theorem t167212_ok : checkTreeNode 11 72 12 [1,4,0,7,10,9,3,11,6,2] [] [] t167212 = true := by
  decide +kernel
def t167211 : CertTree := (.conflictDup 1 4 4 7)
theorem t167211_ok : checkTreeNode 11 72 12 [1,4,11,7,10,9,3,0,6,2] [] [] t167211 = true := by
  decide +kernel
def t167210 : CertTree := (.advance 5 7 t195901)
theorem t167210_ok : checkTreeNode 11 72 12 [1,4,0,7,10,9,3,0,6,2] [11] [] t167210 = true := by
  dsimp only [t167210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195901_ok]
  decide +kernel
def t167209 : CertTree := (.conflictDup 2 4 7 9)
theorem t167209_ok : checkTreeNode 11 72 12 [1,4,10,7,0,9,3,11,6,2] [] [] t167209 = true := by
  decide +kernel
def t167208 : CertTree := (.advance 5 7 t195900)
theorem t167208_ok : checkTreeNode 11 72 12 [1,4,10,7,11,9,3,0,6,2] [] [] t167208 = true := by
  dsimp only [t167208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195900_ok]
  decide +kernel
def t167207 : CertTree := (.advance 5 7 t195899)
theorem t167207_ok : checkTreeNode 11 72 12 [1,4,10,7,0,9,3,0,6,2] [11] [] t167207 = true := by
  dsimp only [t167207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195899_ok]
  decide +kernel
def t167206 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t167206_ok : checkTreeNode 11 72 12 [1,4,0,7,0,9,3,11,6,2] [10] [] t167206 = true := by
  decide +kernel
def t167205 : CertTree := (.advance 5 7 t195898)
theorem t167205_ok : checkTreeNode 11 72 12 [1,4,0,7,11,9,3,0,6,2] [10] [] t167205 = true := by
  dsimp only [t167205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195898_ok]
  decide +kernel
def t167204 : CertTree := (.advance 5 7 t195897)
theorem t167204_ok : checkTreeNode 11 72 12 [1,4,11,7,0,9,3,0,6,2] [10] [] t167204 = true := by
  dsimp only [t167204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195897_ok]
  decide +kernel
def t167203 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t167203_ok : checkTreeNode 11 72 12 [1,4,0,7,0,9,3,0,6,2] [11,10] [] t167203 = true := by
  decide +kernel
def t167202 : CertTree := (.conflictDup 4 6 7 10)
theorem t167202_ok : checkTreeNode 11 72 12 [1,4,0,7,9,10,3,11,6,2] [] [] t167202 = true := by
  decide +kernel
def t167201 : CertTree := (.conflictDup 1 4 4 7)
theorem t167201_ok : checkTreeNode 11 72 12 [1,4,11,7,9,10,3,0,6,2] [] [] t167201 = true := by
  decide +kernel
def t167200 : CertTree := (.branch false t195894 [(2,t195895),(7,t195896)])
theorem t167200_ok : checkTreeNode 11 72 12 [1,4,0,7,9,10,3,0,6,2] [11] [] t167200 = true := by
  dsimp only [t167200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195894_ok,t195895_ok,t195896_ok]
  decide +kernel
def t167199 : CertTree := (.conflictDup 2 4 7 9)
theorem t167199_ok : checkTreeNode 11 72 12 [1,4,10,7,9,0,3,11,6,2] [] [] t167199 = true := by
  decide +kernel
def t167198 : CertTree := (.conflictDup 1 3 5 7)
theorem t167198_ok : checkTreeNode 11 72 12 [1,4,10,7,9,11,3,0,6,2] [] [] t167198 = true := by
  decide +kernel
def t167197 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167197_ok : checkTreeNode 11 72 12 [1,4,10,7,9,0,3,0,6,2] [11] [] t167197 = true := by
  decide +kernel
def t167196 : CertTree := (.branch false t195891 [(2,t195892),(5,t195893)])
theorem t167196_ok : checkTreeNode 11 72 12 [1,4,0,7,9,0,3,11,6,2] [10] [] t167196 = true := by
  dsimp only [t167196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195891_ok,t195892_ok,t195893_ok]
  decide +kernel
def t167195 : CertTree := (.branch false t195888 [(2,t195889),(7,t195890)])
theorem t167195_ok : checkTreeNode 11 72 12 [1,4,0,7,9,11,3,0,6,2] [10] [] t167195 = true := by
  dsimp only [t167195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195888_ok,t195889_ok,t195890_ok]
  decide +kernel
def t167194 : CertTree := (.conflictDup 0 3 3 5)
theorem t167194_ok : checkTreeNode 11 72 12 [1,4,11,7,9,0,3,0,6,2] [10] [] t167194 = true := by
  decide +kernel
def t167193 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167193_ok : checkTreeNode 11 72 12 [1,4,0,7,9,0,3,0,6,2] [11,10] [] t167193 = true := by
  decide +kernel
def t167192 : CertTree := (.conflictDup 3 5 7 9)
theorem t167192_ok : checkTreeNode 11 72 12 [1,4,9,7,10,0,3,11,6,2] [] [] t167192 = true := by
  decide +kernel
def t167191 : CertTree := (.conflictDup 0 3 5 7)
theorem t167191_ok : checkTreeNode 11 72 12 [1,4,9,7,10,11,3,0,6,2] [] [] t167191 = true := by
  decide +kernel
def t167190 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167190_ok : checkTreeNode 11 72 12 [1,4,9,7,10,0,3,0,6,2] [11] [] t167190 = true := by
  decide +kernel
def t167189 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t167189_ok : checkTreeNode 11 72 12 [1,4,0,7,0,10,3,11,6,2] [9] [] t167189 = true := by
  decide +kernel
def t167188 : CertTree := (.branch false t195885 [(2,t195886),(7,t195887)])
theorem t167188_ok : checkTreeNode 11 72 12 [1,4,0,7,11,10,3,0,6,2] [9] [] t167188 = true := by
  dsimp only [t167188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195885_ok,t195886_ok,t195887_ok]
  decide +kernel
def t167187 : CertTree := (.branch false t195882 [(4,t195883),(7,t195884)])
theorem t167187_ok : checkTreeNode 11 72 12 [1,4,11,7,0,10,3,0,6,2] [9] [] t167187 = true := by
  dsimp only [t167187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195882_ok,t195883_ok,t195884_ok]
  decide +kernel
def t167186 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t167186_ok : checkTreeNode 11 72 12 [1,4,0,7,0,10,3,0,6,2] [11,9] [] t167186 = true := by
  decide +kernel
def t167185 : CertTree := (.conflictDup 3 5 7 9)
theorem t167185_ok : checkTreeNode 11 72 12 [1,4,0,7,10,0,3,11,6,2] [9] [] t167185 = true := by
  decide +kernel
def t167184 : CertTree := (.branch false t195879 [(2,t195880),(7,t195881)])
theorem t167184_ok : checkTreeNode 11 72 12 [1,4,0,7,10,11,3,0,6,2] [9] [] t167184 = true := by
  dsimp only [t167184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195879_ok,t195880_ok,t195881_ok]
  decide +kernel
def t167183 : CertTree := (.branch false t195876 [(5,t195877),(7,t195878)])
theorem t167183_ok : checkTreeNode 11 72 12 [1,4,11,7,10,0,3,0,6,2] [9] [] t167183 = true := by
  dsimp only [t167183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195876_ok,t195877_ok,t195878_ok]
  decide +kernel
def t167182 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167182_ok : checkTreeNode 11 72 12 [1,4,0,7,10,0,3,0,6,2] [11,9] [] t167182 = true := by
  decide +kernel
def t167181 : CertTree := (.advance 0 3 t195875)
theorem t167181_ok : checkTreeNode 11 72 12 [1,4,7,0,9,0,3,10,6,2] [] [] t167181 = true := by
  dsimp only [t167181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195875_ok]
  decide +kernel
def t167180 : CertTree := (.advance 0 3 t195874)
theorem t167180_ok : checkTreeNode 11 72 12 [1,4,7,0,9,10,3,0,6,2] [] [] t167180 = true := by
  dsimp only [t167180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195874_ok]
  decide +kernel
def t167179 : CertTree := (.advance 0 3 t195873)
theorem t167179_ok : checkTreeNode 11 72 12 [1,4,7,10,9,0,3,0,6,2] [] [] t167179 = true := by
  dsimp only [t167179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195873_ok]
  decide +kernel
def t167178 : CertTree := (.advance 0 3 t195872)
theorem t167178_ok : checkTreeNode 11 72 12 [1,4,7,9,0,10,3,0,6,2] [] [] t167178 = true := by
  dsimp only [t167178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195872_ok]
  decide +kernel
def t167177 : CertTree := (.advance 0 3 t195871)
theorem t167177_ok : checkTreeNode 11 72 12 [1,4,7,9,10,0,3,0,6,2] [] [] t167177 = true := by
  dsimp only [t167177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195871_ok]
  decide +kernel
def t130676 : CertTree := (.branch false t167278 [(2,t167279),(3,t167280),(5,t167281)])
theorem t130676_ok : checkTreeNode 11 72 11 [1,4,0,0,9,0,3,7,6,2] [] [] t130676 = true := by
  dsimp only [t130676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167278_ok,t167279_ok,t167280_ok,t167281_ok]
  decide +kernel
def t130675 : CertTree := (.branch false t167274 [(2,t167275),(4,t167276),(5,t167277)])
theorem t130675_ok : checkTreeNode 11 72 11 [1,4,0,9,0,0,3,7,6,2] [] [] t130675 = true := by
  dsimp only [t130675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167274_ok,t167275_ok,t167276_ok,t167277_ok]
  decide +kernel
def t130674 : CertTree := (.branch false t167270 [(2,t167271),(3,t167272),(4,t167273)])
theorem t130674_ok : checkTreeNode 11 72 11 [1,4,0,0,0,7,3,9,6,2] [] [] t130674 = true := by
  dsimp only [t130674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167270_ok,t167271_ok,t167272_ok,t167273_ok]
  decide +kernel
def t130673 : CertTree := (.branch false t167266 [(2,t167267),(3,t167268),(7,t167269)])
theorem t130673_ok : checkTreeNode 11 72 11 [1,4,0,0,9,7,3,0,6,2] [] [] t130673 = true := by
  dsimp only [t130673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167266_ok,t167267_ok,t167268_ok,t167269_ok]
  decide +kernel
def t130672 : CertTree := (.branch false t167262 [(2,t167263),(4,t167264),(7,t167265)])
theorem t130672_ok : checkTreeNode 11 72 11 [1,4,0,9,0,7,3,0,6,2] [] [] t130672 = true := by
  dsimp only [t130672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167262_ok,t167263_ok,t167264_ok,t167265_ok]
  decide +kernel
def t130671 : CertTree := (.branch false t167258 [(3,t167259),(4,t167260),(7,t167261)])
theorem t130671_ok : checkTreeNode 11 72 11 [1,4,9,0,0,7,3,0,6,2] [] [] t130671 = true := by
  dsimp only [t130671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167258_ok,t167259_ok,t167260_ok,t167261_ok]
  decide +kernel
def t130670 : CertTree := (.conflictDup 4 6 7 10)
theorem t130670_ok : checkTreeNode 11 72 11 [1,4,0,0,7,10,3,9,6,2] [] [] t130670 = true := by
  decide +kernel
def t130669 : CertTree := (.conflictDup 3 5 7 10)
theorem t130669_ok : checkTreeNode 11 72 11 [1,4,0,10,7,0,3,9,6,2] [] [] t130669 = true := by
  decide +kernel
def t130668 : CertTree := (.conflictDup 0 3 7 9)
theorem t130668_ok : checkTreeNode 11 72 11 [1,4,10,0,7,0,3,9,6,2] [] [] t130668 = true := by
  decide +kernel
def t130667 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t130667_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,3,9,6,2] [10] [] t130667 = true := by
  decide +kernel
def t130666 : CertTree := (.conflictDup 4 6 7 9)
theorem t130666_ok : checkTreeNode 11 72 11 [1,4,0,0,7,9,3,10,6,2] [] [] t130666 = true := by
  decide +kernel
def t130665 : CertTree := (.branch false t167255 [(2,t167256),(7,t167257)])
theorem t130665_ok : checkTreeNode 11 72 11 [1,4,0,10,7,9,3,0,6,2] [] [] t130665 = true := by
  dsimp only [t130665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167255_ok,t167256_ok,t167257_ok]
  decide +kernel
def t130664 : CertTree := (.branch false t167252 [(3,t167253),(7,t167254)])
theorem t130664_ok : checkTreeNode 11 72 11 [1,4,10,0,7,9,3,0,6,2] [] [] t130664 = true := by
  dsimp only [t130664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167252_ok,t167253_ok,t167254_ok]
  decide +kernel
def t130663 : CertTree := (.branch false t167248 [(2,t167249),(3,t167250),(7,t167251)])
theorem t130663_ok : checkTreeNode 11 72 11 [1,4,0,0,7,9,3,0,6,2] [10] [] t130663 = true := by
  dsimp only [t130663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167248_ok,t167249_ok,t167250_ok,t167251_ok]
  decide +kernel
def t130662 : CertTree := (.conflictDup 3 5 7 9)
theorem t130662_ok : checkTreeNode 11 72 11 [1,4,0,9,7,0,3,10,6,2] [] [] t130662 = true := by
  decide +kernel
def t130661 : CertTree := (.branch false t167245 [(2,t167246),(7,t167247)])
theorem t130661_ok : checkTreeNode 11 72 11 [1,4,0,9,7,10,3,0,6,2] [] [] t130661 = true := by
  dsimp only [t130661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167245_ok,t167246_ok,t167247_ok]
  decide +kernel
def t130660 : CertTree := (.branch false t167242 [(5,t167243),(7,t167244)])
theorem t130660_ok : checkTreeNode 11 72 11 [1,4,10,9,7,0,3,0,6,2] [] [] t130660 = true := by
  dsimp only [t130660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167242_ok,t167243_ok,t167244_ok]
  decide +kernel
def t130659 : CertTree := (.branch false t167238 [(2,t167239),(5,t167240),(7,t167241)])
theorem t130659_ok : checkTreeNode 11 72 11 [1,4,0,9,7,0,3,0,6,2] [10] [] t130659 = true := by
  dsimp only [t130659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167238_ok,t167239_ok,t167240_ok,t167241_ok]
  decide +kernel
def t130658 : CertTree := (.conflictDup 1 3 6 8)
theorem t130658_ok : checkTreeNode 11 72 11 [1,4,9,0,7,0,3,10,6,2] [] [] t130658 = true := by
  decide +kernel
def t130657 : CertTree := (.conflictDup 1 3 5 7)
theorem t130657_ok : checkTreeNode 11 72 11 [1,4,9,0,7,10,3,0,6,2] [] [] t130657 = true := by
  decide +kernel
def t130656 : CertTree := (.branch false t167235 [(5,t167236),(7,t167237)])
theorem t130656_ok : checkTreeNode 11 72 11 [1,4,9,10,7,0,3,0,6,2] [] [] t130656 = true := by
  dsimp only [t130656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167235_ok,t167236_ok,t167237_ok]
  decide +kernel
def t130655 : CertTree := (.branch false t167231 [(3,t167232),(5,t167233),(7,t167234)])
theorem t130655_ok : checkTreeNode 11 72 11 [1,4,9,0,7,0,3,0,6,2] [10] [] t130655 = true := by
  dsimp only [t130655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167231_ok,t167232_ok,t167233_ok,t167234_ok]
  decide +kernel
def t130654 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t130654_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,3,10,6,2] [9] [] t130654 = true := by
  decide +kernel
def t130653 : CertTree := (.branch false t167227 [(2,t167228),(3,t167229),(7,t167230)])
theorem t130653_ok : checkTreeNode 11 72 11 [1,4,0,0,7,10,3,0,6,2] [9] [] t130653 = true := by
  dsimp only [t130653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167227_ok,t167228_ok,t167229_ok,t167230_ok]
  decide +kernel
def t130652 : CertTree := (.branch false t167223 [(2,t167224),(5,t167225),(7,t167226)])
theorem t130652_ok : checkTreeNode 11 72 11 [1,4,0,10,7,0,3,0,6,2] [9] [] t130652 = true := by
  dsimp only [t130652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167223_ok,t167224_ok,t167225_ok,t167226_ok]
  decide +kernel
def t130651 : CertTree := (.branch false t167219 [(3,t167220),(5,t167221),(7,t167222)])
theorem t130651_ok : checkTreeNode 11 72 11 [1,4,10,0,7,0,3,0,6,2] [9] [] t130651 = true := by
  dsimp only [t130651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167219_ok,t167220_ok,t167221_ok,t167222_ok]
  decide +kernel
def t130650 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t130650_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,3,0,6,2] [10,9] [] t130650 = true := by
  decide +kernel
def t130649 : CertTree := (.branch false t167216 [(2,t167217),(4,t167218)])
theorem t130649_ok : checkTreeNode 11 72 11 [1,4,0,7,0,10,3,9,6,2] [] [] t130649 = true := by
  dsimp only [t130649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167216_ok,t167217_ok,t167218_ok]
  decide +kernel
def t130648 : CertTree := (.conflictDup 3 5 7 10)
theorem t130648_ok : checkTreeNode 11 72 11 [1,4,0,7,10,0,3,9,6,2] [] [] t130648 = true := by
  decide +kernel
def t130647 : CertTree := (.conflictDup 2 4 7 10)
theorem t130647_ok : checkTreeNode 11 72 11 [1,4,10,7,0,0,3,9,6,2] [] [] t130647 = true := by
  decide +kernel
def t130646 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t130646_ok : checkTreeNode 11 72 11 [1,4,0,7,0,0,3,9,6,2] [10] [] t130646 = true := by
  decide +kernel
def t130645 : CertTree := (.branch false t167213 [(2,t167214),(4,t167215)])
theorem t130645_ok : checkTreeNode 11 72 11 [1,4,0,7,0,9,3,10,6,2] [] [] t130645 = true := by
  dsimp only [t130645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167213_ok,t167214_ok,t167215_ok]
  decide +kernel
def t130644 : CertTree := (.branch false t167210 [(2,t167211),(7,t167212)])
theorem t130644_ok : checkTreeNode 11 72 11 [1,4,0,7,10,9,3,0,6,2] [] [] t130644 = true := by
  dsimp only [t130644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167210_ok,t167211_ok,t167212_ok]
  decide +kernel
def t130643 : CertTree := (.branch false t167207 [(4,t167208),(7,t167209)])
theorem t130643_ok : checkTreeNode 11 72 11 [1,4,10,7,0,9,3,0,6,2] [] [] t130643 = true := by
  dsimp only [t130643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167207_ok,t167208_ok,t167209_ok]
  decide +kernel
def t130642 : CertTree := (.branch false t167203 [(2,t167204),(4,t167205),(7,t167206)])
theorem t130642_ok : checkTreeNode 11 72 11 [1,4,0,7,0,9,3,0,6,2] [10] [] t130642 = true := by
  dsimp only [t130642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167203_ok,t167204_ok,t167205_ok,t167206_ok]
  decide +kernel
def t130641 : CertTree := (.conflictDup 3 5 7 9)
theorem t130641_ok : checkTreeNode 11 72 11 [1,4,0,7,9,0,3,10,6,2] [] [] t130641 = true := by
  decide +kernel
def t130640 : CertTree := (.branch false t167200 [(2,t167201),(7,t167202)])
theorem t130640_ok : checkTreeNode 11 72 11 [1,4,0,7,9,10,3,0,6,2] [] [] t130640 = true := by
  dsimp only [t130640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167200_ok,t167201_ok,t167202_ok]
  decide +kernel
def t130639 : CertTree := (.branch false t167197 [(5,t167198),(7,t167199)])
theorem t130639_ok : checkTreeNode 11 72 11 [1,4,10,7,9,0,3,0,6,2] [] [] t130639 = true := by
  dsimp only [t130639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167197_ok,t167198_ok,t167199_ok]
  decide +kernel
def t130638 : CertTree := (.branch false t167193 [(2,t167194),(5,t167195),(7,t167196)])
theorem t130638_ok : checkTreeNode 11 72 11 [1,4,0,7,9,0,3,0,6,2] [10] [] t130638 = true := by
  dsimp only [t130638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167193_ok,t167194_ok,t167195_ok,t167196_ok]
  decide +kernel
def t130637 : CertTree := (.conflictDup 2 4 7 9)
theorem t130637_ok : checkTreeNode 11 72 11 [1,4,9,7,0,0,3,10,6,2] [] [] t130637 = true := by
  decide +kernel
def t130636 : CertTree := (.conflictDup 1 3 5 7)
theorem t130636_ok : checkTreeNode 11 72 11 [1,4,9,7,0,10,3,0,6,2] [] [] t130636 = true := by
  decide +kernel
def t130635 : CertTree := (.branch false t167190 [(5,t167191),(7,t167192)])
theorem t130635_ok : checkTreeNode 11 72 11 [1,4,9,7,10,0,3,0,6,2] [] [] t130635 = true := by
  dsimp only [t130635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167190_ok,t167191_ok,t167192_ok]
  decide +kernel
def t130634 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t130634_ok : checkTreeNode 11 72 11 [1,4,9,7,0,0,3,0,6,2] [10] [] t130634 = true := by
  decide +kernel
def t130633 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t130633_ok : checkTreeNode 11 72 11 [1,4,0,7,0,0,3,10,6,2] [9] [] t130633 = true := by
  decide +kernel
def t130632 : CertTree := (.branch false t167186 [(2,t167187),(4,t167188),(7,t167189)])
theorem t130632_ok : checkTreeNode 11 72 11 [1,4,0,7,0,10,3,0,6,2] [9] [] t130632 = true := by
  dsimp only [t130632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167186_ok,t167187_ok,t167188_ok,t167189_ok]
  decide +kernel
def t130631 : CertTree := (.branch false t167182 [(2,t167183),(5,t167184),(7,t167185)])
theorem t130631_ok : checkTreeNode 11 72 11 [1,4,0,7,10,0,3,0,6,2] [9] [] t130631 = true := by
  dsimp only [t130631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167182_ok,t167183_ok,t167184_ok,t167185_ok]
  decide +kernel
def t130630 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t130630_ok : checkTreeNode 11 72 11 [1,4,10,7,0,0,3,0,6,2] [9] [] t130630 = true := by
  decide +kernel
def t130629 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t130629_ok : checkTreeNode 11 72 11 [1,4,0,7,0,0,3,0,6,2] [10,9] [] t130629 = true := by
  decide +kernel
def t130628 : CertTree := (.advance 1 3 t167181)
theorem t130628_ok : checkTreeNode 11 72 11 [1,4,7,0,9,0,3,10,6,2] [] [] t130628 = true := by
  dsimp only [t130628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167181_ok]
  decide +kernel
def t130627 : CertTree := (.advance 1 3 t167180)
theorem t130627_ok : checkTreeNode 11 72 11 [1,4,7,0,9,10,3,0,6,2] [] [] t130627 = true := by
  dsimp only [t130627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167180_ok]
  decide +kernel
def t130626 : CertTree := (.advance 1 3 t167179)
theorem t130626_ok : checkTreeNode 11 72 11 [1,4,7,10,9,0,3,0,6,2] [] [] t130626 = true := by
  dsimp only [t130626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167179_ok]
  decide +kernel
def t130625 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t130625_ok : checkTreeNode 11 72 11 [1,4,7,0,9,0,3,0,6,2] [10] [] t130625 = true := by
  decide +kernel
def t130624 : CertTree := (.conflictDup 2 4 7 9)
theorem t130624_ok : checkTreeNode 11 72 11 [1,4,7,9,0,0,3,10,6,2] [] [] t130624 = true := by
  decide +kernel
def t130623 : CertTree := (.advance 1 3 t167178)
theorem t130623_ok : checkTreeNode 11 72 11 [1,4,7,9,0,10,3,0,6,2] [] [] t130623 = true := by
  dsimp only [t130623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167178_ok]
  decide +kernel
def t130622 : CertTree := (.advance 1 3 t167177)
theorem t130622_ok : checkTreeNode 11 72 11 [1,4,7,9,10,0,3,0,6,2] [] [] t130622 = true := by
  dsimp only [t130622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167177_ok]
  decide +kernel
def t130621 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t130621_ok : checkTreeNode 11 72 11 [1,4,7,9,0,0,3,0,6,2] [10] [] t130621 = true := by
  decide +kernel
def t90991 : CertTree := (.dual 9 [(2,p 0x34b1c318818c2),(1,p 0x3491c318818c2),(1,p 0x162108)] [])
theorem t90991_ok : checkTreeNode 11 72 10 [1,4,0,0,0,9,3,7,6,2] [] [] t90991 = true := by
  decide +kernel
def t90990 : CertTree := (.advance 6 8 t130676)
theorem t90990_ok : checkTreeNode 11 72 10 [1,4,0,0,9,0,3,7,6,2] [] [] t90990 = true := by
  dsimp only [t90990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130676_ok]
  decide +kernel
def t90989 : CertTree := (.advance 6 8 t130675)
theorem t90989_ok : checkTreeNode 11 72 10 [1,4,0,9,0,0,3,7,6,2] [] [] t90989 = true := by
  dsimp only [t90989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130675_ok]
  decide +kernel
def t90988 : CertTree := (.conflictDup 1 3 7 9)
theorem t90988_ok : checkTreeNode 11 72 10 [1,4,9,0,0,0,3,7,6,2] [] [] t90988 = true := by
  decide +kernel
def t90987 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t90987_ok : checkTreeNode 11 72 10 [1,4,0,0,0,0,3,7,6,2] [9] [] t90987 = true := by
  decide +kernel
def t90986 : CertTree := (.advance 5 7 t130674)
theorem t90986_ok : checkTreeNode 11 72 10 [1,4,0,0,0,7,3,9,6,2] [] [] t90986 = true := by
  dsimp only [t90986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130674_ok]
  decide +kernel
def t90985 : CertTree := (.advance 5 7 t130673)
theorem t90985_ok : checkTreeNode 11 72 10 [1,4,0,0,9,7,3,0,6,2] [] [] t90985 = true := by
  dsimp only [t90985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130673_ok]
  decide +kernel
def t90984 : CertTree := (.advance 5 7 t130672)
theorem t90984_ok : checkTreeNode 11 72 10 [1,4,0,9,0,7,3,0,6,2] [] [] t90984 = true := by
  dsimp only [t90984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130672_ok]
  decide +kernel
def t90983 : CertTree := (.advance 5 7 t130671)
theorem t90983_ok : checkTreeNode 11 72 10 [1,4,9,0,0,7,3,0,6,2] [] [] t90983 = true := by
  dsimp only [t90983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130671_ok]
  decide +kernel
def t90982 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t90982_ok : checkTreeNode 11 72 10 [1,4,0,0,0,7,3,0,6,2] [9] [] t90982 = true := by
  decide +kernel
def t90981 : CertTree := (.branch false t130667 [(2,t130668),(3,t130669),(5,t130670)])
theorem t90981_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,3,9,6,2] [] [] t90981 = true := by
  dsimp only [t90981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130667_ok,t130668_ok,t130669_ok,t130670_ok]
  decide +kernel
def t90980 : CertTree := (.branch false t130663 [(2,t130664),(3,t130665),(7,t130666)])
theorem t90980_ok : checkTreeNode 11 72 10 [1,4,0,0,7,9,3,0,6,2] [] [] t90980 = true := by
  dsimp only [t90980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130663_ok,t130664_ok,t130665_ok,t130666_ok]
  decide +kernel
def t90979 : CertTree := (.branch false t130659 [(2,t130660),(5,t130661),(7,t130662)])
theorem t90979_ok : checkTreeNode 11 72 10 [1,4,0,9,7,0,3,0,6,2] [] [] t90979 = true := by
  dsimp only [t90979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130659_ok,t130660_ok,t130661_ok,t130662_ok]
  decide +kernel
def t90978 : CertTree := (.branch false t130655 [(3,t130656),(5,t130657),(7,t130658)])
theorem t90978_ok : checkTreeNode 11 72 10 [1,4,9,0,7,0,3,0,6,2] [] [] t90978 = true := by
  dsimp only [t90978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130655_ok,t130656_ok,t130657_ok,t130658_ok]
  decide +kernel
def t90977 : CertTree := (.branch false t130650 [(2,t130651),(3,t130652),(5,t130653),(7,t130654)])
theorem t90977_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,3,0,6,2] [9] [] t90977 = true := by
  dsimp only [t90977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130650_ok,t130651_ok,t130652_ok,t130653_ok,t130654_ok]
  decide +kernel
def t90976 : CertTree := (.branch false t130646 [(2,t130647),(4,t130648),(5,t130649)])
theorem t90976_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,3,9,6,2] [] [] t90976 = true := by
  dsimp only [t90976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130646_ok,t130647_ok,t130648_ok,t130649_ok]
  decide +kernel
def t90975 : CertTree := (.branch false t130642 [(2,t130643),(4,t130644),(7,t130645)])
theorem t90975_ok : checkTreeNode 11 72 10 [1,4,0,7,0,9,3,0,6,2] [] [] t90975 = true := by
  dsimp only [t90975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130642_ok,t130643_ok,t130644_ok,t130645_ok]
  decide +kernel
def t90974 : CertTree := (.branch false t130638 [(2,t130639),(5,t130640),(7,t130641)])
theorem t90974_ok : checkTreeNode 11 72 10 [1,4,0,7,9,0,3,0,6,2] [] [] t90974 = true := by
  dsimp only [t90974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130638_ok,t130639_ok,t130640_ok,t130641_ok]
  decide +kernel
def t90973 : CertTree := (.branch false t130634 [(4,t130635),(5,t130636),(7,t130637)])
theorem t90973_ok : checkTreeNode 11 72 10 [1,4,9,7,0,0,3,0,6,2] [] [] t90973 = true := by
  dsimp only [t90973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130634_ok,t130635_ok,t130636_ok,t130637_ok]
  decide +kernel
def t90972 : CertTree := (.branch false t130629 [(2,t130630),(4,t130631),(5,t130632),(7,t130633)])
theorem t90972_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,3,0,6,2] [9] [] t90972 = true := by
  dsimp only [t90972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130629_ok,t130630_ok,t130631_ok,t130632_ok,t130633_ok]
  decide +kernel
def t90971 : CertTree := (.conflictDup 0 3 6 8)
theorem t90971_ok : checkTreeNode 11 72 10 [1,4,7,0,0,0,3,9,6,2] [] [] t90971 = true := by
  decide +kernel
def t90970 : CertTree := (.conflictDup 0 3 5 7)
theorem t90970_ok : checkTreeNode 11 72 10 [1,4,7,0,0,9,3,0,6,2] [] [] t90970 = true := by
  decide +kernel
def t90969 : CertTree := (.branch false t130625 [(3,t130626),(5,t130627),(7,t130628)])
theorem t90969_ok : checkTreeNode 11 72 10 [1,4,7,0,9,0,3,0,6,2] [] [] t90969 = true := by
  dsimp only [t90969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130625_ok,t130626_ok,t130627_ok,t130628_ok]
  decide +kernel
def t90968 : CertTree := (.branch false t130621 [(4,t130622),(5,t130623),(7,t130624)])
theorem t90968_ok : checkTreeNode 11 72 10 [1,4,7,9,0,0,3,0,6,2] [] [] t90968 = true := by
  dsimp only [t90968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130621_ok,t130622_ok,t130623_ok,t130624_ok]
  decide +kernel
def t90967 : CertTree := (.dual 2 [(1,p 0x21081a5922106),(1,p 0x21081a294a)] [])
theorem t90967_ok : checkTreeNode 11 72 10 [1,4,7,0,0,0,3,0,6,2] [9] [] t90967 = true := by
  decide +kernel
def t54915 : CertTree := (.branch false t90987 [(2,t90988),(3,t90989),(4,t90990),(5,t90991)])
theorem t54915_ok : checkTreeNode 11 72 9 [1,4,0,0,0,0,3,7,6,2] [] [] t54915 = true := by
  dsimp only [t54915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90987_ok,t90988_ok,t90989_ok,t90990_ok,t90991_ok]
  decide +kernel
def t54914 : CertTree := (.branch false t90982 [(2,t90983),(3,t90984),(4,t90985),(7,t90986)])
theorem t54914_ok : checkTreeNode 11 72 9 [1,4,0,0,0,7,3,0,6,2] [] [] t54914 = true := by
  dsimp only [t54914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90982_ok,t90983_ok,t90984_ok,t90985_ok,t90986_ok]
  decide +kernel
def t54913 : CertTree := (.branch false t90977 [(2,t90978),(3,t90979),(5,t90980),(7,t90981)])
theorem t54913_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,3,0,6,2] [] [] t54913 = true := by
  dsimp only [t54913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90977_ok,t90978_ok,t90979_ok,t90980_ok,t90981_ok]
  decide +kernel
def t54912 : CertTree := (.branch false t90972 [(2,t90973),(4,t90974),(5,t90975),(7,t90976)])
theorem t54912_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,3,0,6,2] [] [] t54912 = true := by
  dsimp only [t54912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90972_ok,t90973_ok,t90974_ok,t90975_ok,t90976_ok]
  decide +kernel
def t54911 : CertTree := (.branch false t90967 [(3,t90968),(4,t90969),(5,t90970),(7,t90971)])
theorem t54911_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,3,0,6,2] [] [] t54911 = true := by
  dsimp only [t54911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90967_ok,t90968_ok,t90969_ok,t90970_ok,t90971_ok]
  decide +kernel
def t28251 : CertTree := (.advance 8 10 t54915)
theorem t28251_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,3,7,6,2] [] [] t28251 = true := by
  dsimp only [t28251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54915_ok]
  decide +kernel
def t28250 : CertTree := (.advance 8 10 t54914)
theorem t28250_ok : checkTreeNode 11 72 8 [1,4,0,0,0,7,3,0,6,2] [] [] t28250 = true := by
  dsimp only [t28250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54914_ok]
  decide +kernel
def t28249 : CertTree := (.advance 8 10 t54913)
theorem t28249_ok : checkTreeNode 11 72 8 [1,4,0,0,7,0,3,0,6,2] [] [] t28249 = true := by
  dsimp only [t28249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54913_ok]
  decide +kernel
def t28248 : CertTree := (.advance 8 10 t54912)
theorem t28248_ok : checkTreeNode 11 72 8 [1,4,0,7,0,0,3,0,6,2] [] [] t28248 = true := by
  dsimp only [t28248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54912_ok]
  decide +kernel
def t28247 : CertTree := (.advance 8 10 t54911)
theorem t28247_ok : checkTreeNode 11 72 8 [1,4,7,0,0,0,3,0,6,2] [] [] t28247 = true := by
  dsimp only [t28247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54911_ok]
  decide +kernel
def t28246 : CertTree := (.dual 10003 [(1429,p 0xa9483913cb24418820c2),(1428,p 0x1a59218c6),(1429,p 0x6962108),(1428,p 0x294a)] [])
theorem t28246_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,3,0,6,2] [7] [] t28246 = true := by
  decide +kernel
def t11886 : CertTree := (.dual 10 [(1,p 0x2a52505513cd2c418820c2),(1,p 0x2a525044f34b1c318818c2),(1,p 0x6962108)] [])
theorem t11886_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,0,3,0,2] [6] [] t11886 = true := by
  decide +kernel
def t11738 : CertTree := (.branch false t28246 [(2,t28247),(3,t28248),(4,t28249),(5,t28250),(7,t28251)])
theorem t11738_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,3,0,6,2] [] [] t11738 = true := by
  dsimp only [t11738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28246_ok,t28247_ok,t28248_ok,t28249_ok,t28250_ok,t28251_ok]
  decide +kernel
end Pure11L72
