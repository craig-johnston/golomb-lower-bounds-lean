import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228890 : CertTree := (.conflictDup 2 6 6 10)
theorem t228890_ok : checkTreeNode 11 72 17 [1,8,16,3,7,5,14,11,2,4] [] [] t228890 = true := by
  decide +kernel
def t228889 : CertTree := (.dual 1 [] [])
theorem t228889_ok : checkTreeNode 11 72 17 [1,8,0,3,7,5,14,11,2,4] [16] [] t228889 = true := by
  decide +kernel
def t228888 : CertTree := (.conflictDup 1 4 7 10)
theorem t228888_ok : checkTreeNode 11 72 17 [1,8,11,3,7,5,13,16,2,4] [] [] t228888 = true := by
  decide +kernel
def t228887 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228887_ok : checkTreeNode 11 72 17 [1,8,11,3,7,5,13,0,2,4] [16] [] t228887 = true := by
  decide +kernel
def t226566 : CertTree := (.branch false t228889 [(2,t228890)])
theorem t226566_ok : checkTreeNode 11 72 16 [1,8,0,3,7,5,14,11,2,4] [] [] t226566 = true := by
  dsimp only [t226566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228889_ok,t228890_ok]
  decide +kernel
def t226565 : CertTree := (.branch false t228887 [(7,t228888)])
theorem t226565_ok : checkTreeNode 11 72 16 [1,8,11,3,7,5,13,0,2,4] [] [] t226565 = true := by
  dsimp only [t226565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228887_ok,t228888_ok]
  decide +kernel
def t221992 : CertTree := (.conflictDup 4 7 7 10)
theorem t221992_ok : checkTreeNode 11 72 15 [1,9,0,3,8,5,7,14,2,4] [] [] t221992 = true := by
  decide +kernel
def t221991 : CertTree := (.conflictDup 1 3 3 7)
theorem t221991_ok : checkTreeNode 11 72 15 [1,9,14,3,8,5,7,0,2,4] [] [] t221991 = true := by
  decide +kernel
def t221990 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t221990_ok : checkTreeNode 11 72 15 [1,9,0,3,8,5,7,0,2,4] [14] [] t221990 = true := by
  decide +kernel
def t221989 : CertTree := (.advance 3 6 t226566)
theorem t221989_ok : checkTreeNode 11 72 15 [1,8,0,3,7,5,14,11,2,4] [] [] t221989 = true := by
  dsimp only [t221989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226566_ok]
  decide +kernel
def t221988 : CertTree := (.conflictDup 2 4 7 10)
theorem t221988_ok : checkTreeNode 11 72 15 [1,8,14,3,7,5,0,11,2,4] [] [] t221988 = true := by
  decide +kernel
def t221987 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221987_ok : checkTreeNode 11 72 15 [1,8,0,3,7,5,0,11,2,4] [14] [] t221987 = true := by
  decide +kernel
def t221986 : CertTree := (.advance 3 6 t226565)
theorem t221986_ok : checkTreeNode 11 72 15 [1,8,11,3,7,5,13,0,2,4] [] [] t221986 = true := by
  dsimp only [t221986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226565_ok]
  decide +kernel
def t211310 : CertTree := (.branch false t221990 [(2,t221991),(7,t221992)])
theorem t211310_ok : checkTreeNode 11 72 14 [1,9,0,3,8,5,7,0,2,4] [] [] t211310 = true := by
  dsimp only [t211310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221990_ok,t221991_ok,t221992_ok]
  decide +kernel
def t211309 : CertTree := (.conflictDup 1 4 6 8)
theorem t211309_ok : checkTreeNode 11 72 14 [1,9,8,3,0,5,7,13,2,4] [] [] t211309 = true := by
  decide +kernel
def t211308 : CertTree := (.conflictDup 0 3 4 6)
theorem t211308_ok : checkTreeNode 11 72 14 [1,9,8,3,13,5,7,0,2,4] [] [] t211308 = true := by
  decide +kernel
def t211307 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t211307_ok : checkTreeNode 11 72 14 [1,9,8,3,0,5,7,0,2,4] [13] [] t211307 = true := by
  decide +kernel
def t211306 : CertTree := (.conflictDup 3 6 7 9)
theorem t211306_ok : checkTreeNode 11 72 14 [1,0,8,3,7,5,9,13,2,4] [] [] t211306 = true := by
  decide +kernel
def t211305 : CertTree := (.conflictDup 0 2 5 7)
theorem t211305_ok : checkTreeNode 11 72 14 [1,13,8,3,7,5,9,0,2,4] [] [] t211305 = true := by
  decide +kernel
def t211304 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t211304_ok : checkTreeNode 11 72 14 [1,0,8,3,7,5,9,0,2,4] [13] [] t211304 = true := by
  decide +kernel
def t211303 : CertTree := (.branch false t221987 [(2,t221988),(6,t221989)])
theorem t211303_ok : checkTreeNode 11 72 14 [1,8,0,3,7,5,0,11,2,4] [] [] t211303 = true := by
  dsimp only [t211303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221987_ok,t221988_ok,t221989_ok]
  decide +kernel
def t211302 : CertTree := (.conflictDup 3 6 7 9)
theorem t211302_ok : checkTreeNode 11 72 14 [1,8,0,3,7,5,11,13,2,4] [] [] t211302 = true := by
  decide +kernel
def t211301 : CertTree := (.conflictDup 2 4 5 7)
theorem t211301_ok : checkTreeNode 11 72 14 [1,8,13,3,7,5,11,0,2,4] [] [] t211301 = true := by
  decide +kernel
def t211300 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t211300_ok : checkTreeNode 11 72 14 [1,8,0,3,7,5,11,0,2,4] [13] [] t211300 = true := by
  decide +kernel
def t211299 : CertTree := (.conflictDup 1 3 7 10)
theorem t211299_ok : checkTreeNode 11 72 14 [1,8,11,3,7,5,0,13,2,4] [] [] t211299 = true := by
  decide +kernel
def t211298 : CertTree := (.advance 2 4 t221986)
theorem t211298_ok : checkTreeNode 11 72 14 [1,8,11,3,7,5,13,0,2,4] [] [] t211298 = true := by
  dsimp only [t211298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221986_ok]
  decide +kernel
def t211297 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t211297_ok : checkTreeNode 11 72 14 [1,8,11,3,7,5,0,0,2,4] [13] [] t211297 = true := by
  decide +kernel
def t211296 : CertTree := (.conflictDup 2 4 7 9)
theorem t211296_ok : checkTreeNode 11 72 14 [1,10,12,3,5,9,7,13,2,4] [] [] t211296 = true := by
  decide +kernel
def t211295 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211295_ok : checkTreeNode 11 72 14 [1,10,12,3,5,9,7,0,2,4] [13] [] t211295 = true := by
  decide +kernel
def t211294 : CertTree := (.conflictDup 1 3 7 10)
theorem t211294_ok : checkTreeNode 11 72 14 [1,10,9,3,5,0,7,13,2,4] [] [] t211294 = true := by
  decide +kernel
def t211293 : CertTree := (.conflictDup 0 3 5 7)
theorem t211293_ok : checkTreeNode 11 72 14 [1,10,9,3,5,13,7,0,2,4] [] [] t211293 = true := by
  decide +kernel
def t211292 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211292_ok : checkTreeNode 11 72 14 [1,10,9,3,5,0,7,0,2,4] [13] [] t211292 = true := by
  decide +kernel
def t211291 : CertTree := (.conflictDup 3 6 7 10)
theorem t211291_ok : checkTreeNode 11 72 14 [1,9,12,3,5,11,7,13,2,4] [] [] t211291 = true := by
  decide +kernel
def t211290 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211290_ok : checkTreeNode 11 72 14 [1,9,12,3,5,11,7,0,2,4] [13] [] t211290 = true := by
  decide +kernel
def t211289 : CertTree := (.conflictDup 3 6 7 9)
theorem t211289_ok : checkTreeNode 11 72 14 [1,10,0,3,5,7,9,13,2,4] [] [] t211289 = true := by
  decide +kernel
def t211288 : CertTree := (.conflictDup 2 4 5 7)
theorem t211288_ok : checkTreeNode 11 72 14 [1,10,13,3,5,7,9,0,2,4] [] [] t211288 = true := by
  decide +kernel
def t211287 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211287_ok : checkTreeNode 11 72 14 [1,10,0,3,5,7,9,0,2,4] [13] [] t211287 = true := by
  decide +kernel
def t211286 : CertTree := (.conflictDup 3 6 7 9)
theorem t211286_ok : checkTreeNode 11 72 14 [1,9,0,3,5,7,11,13,2,4] [] [] t211286 = true := by
  decide +kernel
def t211285 : CertTree := (.conflictDup 0 3 4 7)
theorem t211285_ok : checkTreeNode 11 72 14 [1,9,13,3,5,7,11,0,2,4] [] [] t211285 = true := by
  decide +kernel
def t211284 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211284_ok : checkTreeNode 11 72 14 [1,9,0,3,5,7,11,0,2,4] [13] [] t211284 = true := by
  decide +kernel
def t211283 : CertTree := (.conflictDup 2 5 7 10)
theorem t211283_ok : checkTreeNode 11 72 14 [1,9,11,3,5,7,0,13,2,4] [] [] t211283 = true := by
  decide +kernel
def t211282 : CertTree := (.conflictDup 1 3 5 7)
theorem t211282_ok : checkTreeNode 11 72 14 [1,9,11,3,5,7,13,0,2,4] [] [] t211282 = true := by
  decide +kernel
def t211281 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t211281_ok : checkTreeNode 11 72 14 [1,9,11,3,5,7,0,0,2,4] [13] [] t211281 = true := by
  decide +kernel
def t211280 : CertTree := (.conflictDup 0 2 7 9)
theorem t211280_ok : checkTreeNode 11 72 14 [1,13,7,3,5,11,9,12,2,4] [] [] t211280 = true := by
  decide +kernel
def t211279 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t211279_ok : checkTreeNode 11 72 14 [1,0,7,3,5,11,9,12,2,4] [13] [] t211279 = true := by
  decide +kernel
def t190397 : CertTree := (.conflictDup 2 5 6 10)
theorem t190397_ok : checkTreeNode 11 72 13 [1,0,8,3,12,5,10,7,2,4] [] [] t190397 = true := by
  decide +kernel
def t190396 : CertTree := (.conflictDup 0 2 7 10)
theorem t190396_ok : checkTreeNode 11 72 13 [1,12,8,3,0,5,10,7,2,4] [] [] t190396 = true := by
  decide +kernel
def t190395 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t190395_ok : checkTreeNode 11 72 13 [1,0,8,3,0,5,10,7,2,4] [12] [] t190395 = true := by
  decide +kernel
def t190394 : CertTree := (.advance 4 6 t211310)
theorem t190394_ok : checkTreeNode 11 72 13 [1,9,0,3,8,5,7,0,2,4] [] [] t190394 = true := by
  dsimp only [t190394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211310_ok]
  decide +kernel
def t190393 : CertTree := (.branch false t211307 [(4,t211308),(7,t211309)])
theorem t190393_ok : checkTreeNode 11 72 13 [1,9,8,3,0,5,7,0,2,4] [] [] t190393 = true := by
  dsimp only [t190393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211307_ok,t211308_ok,t211309_ok]
  decide +kernel
def t190392 : CertTree := (.branch false t211304 [(1,t211305),(7,t211306)])
theorem t190392_ok : checkTreeNode 11 72 13 [1,0,8,3,7,5,9,0,2,4] [] [] t190392 = true := by
  dsimp only [t190392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211304_ok,t211305_ok,t211306_ok]
  decide +kernel
def t190391 : CertTree := (.advance 7 9 t211303)
theorem t190391_ok : checkTreeNode 11 72 13 [1,8,0,3,7,5,0,11,2,4] [] [] t190391 = true := by
  dsimp only [t190391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211303_ok]
  decide +kernel
def t190390 : CertTree := (.branch false t211300 [(2,t211301),(7,t211302)])
theorem t190390_ok : checkTreeNode 11 72 13 [1,8,0,3,7,5,11,0,2,4] [] [] t190390 = true := by
  dsimp only [t190390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211300_ok,t211301_ok,t211302_ok]
  decide +kernel
def t190389 : CertTree := (.branch false t211297 [(6,t211298),(7,t211299)])
theorem t190389_ok : checkTreeNode 11 72 13 [1,8,11,3,7,5,0,0,2,4] [] [] t190389 = true := by
  dsimp only [t190389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211297_ok,t211298_ok,t211299_ok]
  decide +kernel
def t190388 : CertTree := (.conflictDup 2 5 7 10)
theorem t190388_ok : checkTreeNode 11 72 13 [1,0,7,3,8,5,9,12,2,4] [] [] t190388 = true := by
  decide +kernel
def t190387 : CertTree := (.conflictDup 1 4 4 7)
theorem t190387_ok : checkTreeNode 11 72 13 [1,12,7,3,8,5,9,0,2,4] [] [] t190387 = true := by
  decide +kernel
def t190386 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190386_ok : checkTreeNode 11 72 13 [1,0,7,3,8,5,9,0,2,4] [12] [] t190386 = true := by
  decide +kernel
def t190385 : CertTree := (.conflictDup 5 7 7 10)
theorem t190385_ok : checkTreeNode 11 72 13 [1,8,7,3,0,5,12,11,2,4] [] [] t190385 = true := by
  decide +kernel
def t190384 : CertTree := (.conflictDup 4 6 7 10)
theorem t190384_ok : checkTreeNode 11 72 13 [1,8,7,3,12,5,0,11,2,4] [] [] t190384 = true := by
  decide +kernel
def t190383 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t190383_ok : checkTreeNode 11 72 13 [1,8,7,3,0,5,0,11,2,4] [12] [] t190383 = true := by
  decide +kernel
def t190382 : CertTree := (.conflictDup 0 4 6 8)
theorem t190382_ok : checkTreeNode 11 72 13 [1,7,10,3,0,5,12,9,2,4] [] [] t190382 = true := by
  decide +kernel
def t190381 : CertTree := (.conflictDup 3 5 7 10)
theorem t190381_ok : checkTreeNode 11 72 13 [1,7,10,3,12,5,0,9,2,4] [] [] t190381 = true := by
  decide +kernel
def t190380 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t190380_ok : checkTreeNode 11 72 13 [1,7,10,3,0,5,0,9,2,4] [12] [] t190380 = true := by
  decide +kernel
def t190379 : CertTree := (.conflictDup 4 6 7 9)
theorem t190379_ok : checkTreeNode 11 72 13 [1,10,0,3,5,9,7,12,2,4] [] [] t190379 = true := by
  decide +kernel
def t190378 : CertTree := (.branch false t211295 [(7,t211296)])
theorem t190378_ok : checkTreeNode 11 72 13 [1,10,12,3,5,9,7,0,2,4] [] [] t190378 = true := by
  dsimp only [t190378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211295_ok,t211296_ok]
  decide +kernel
def t190377 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t190377_ok : checkTreeNode 11 72 13 [1,10,0,3,5,9,7,0,2,4] [12] [] t190377 = true := by
  decide +kernel
def t190376 : CertTree := (.branch false t211292 [(5,t211293),(7,t211294)])
theorem t190376_ok : checkTreeNode 11 72 13 [1,10,9,3,5,0,7,0,2,4] [] [] t190376 = true := by
  dsimp only [t190376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211292_ok,t211293_ok,t211294_ok]
  decide +kernel
def t190375 : CertTree := (.conflictDup 4 6 7 10)
theorem t190375_ok : checkTreeNode 11 72 13 [1,9,0,3,5,12,7,11,2,4] [] [] t190375 = true := by
  decide +kernel
def t190374 : CertTree := (.conflictDup 1 4 6 10)
theorem t190374_ok : checkTreeNode 11 72 13 [1,9,12,3,5,0,7,11,2,4] [] [] t190374 = true := by
  decide +kernel
def t190373 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t190373_ok : checkTreeNode 11 72 13 [1,9,0,3,5,0,7,11,2,4] [12] [] t190373 = true := by
  decide +kernel
def t190372 : CertTree := (.conflictDup 5 7 7 10)
theorem t190372_ok : checkTreeNode 11 72 13 [1,9,0,3,5,11,7,12,2,4] [] [] t190372 = true := by
  decide +kernel
def t190371 : CertTree := (.branch false t211290 [(7,t211291)])
theorem t190371_ok : checkTreeNode 11 72 13 [1,9,12,3,5,11,7,0,2,4] [] [] t190371 = true := by
  dsimp only [t190371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211290_ok,t211291_ok]
  decide +kernel
def t190370 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t190370_ok : checkTreeNode 11 72 13 [1,9,0,3,5,11,7,0,2,4] [12] [] t190370 = true := by
  decide +kernel
def t190369 : CertTree := (.conflictDup 2 4 7 9)
theorem t190369_ok : checkTreeNode 11 72 13 [1,9,11,3,5,0,7,12,2,4] [] [] t190369 = true := by
  decide +kernel
def t190368 : CertTree := (.conflictDup 2 5 5 7)
theorem t190368_ok : checkTreeNode 11 72 13 [1,9,11,3,5,12,7,0,2,4] [] [] t190368 = true := by
  decide +kernel
def t190367 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t190367_ok : checkTreeNode 11 72 13 [1,9,11,3,5,0,7,0,2,4] [12] [] t190367 = true := by
  decide +kernel
def t190366 : CertTree := (.branch false t211287 [(2,t211288),(7,t211289)])
theorem t190366_ok : checkTreeNode 11 72 13 [1,10,0,3,5,7,9,0,2,4] [] [] t190366 = true := by
  dsimp only [t190366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211287_ok,t211288_ok,t211289_ok]
  decide +kernel
def t190365 : CertTree := (.branch false t211284 [(2,t211285),(7,t211286)])
theorem t190365_ok : checkTreeNode 11 72 13 [1,9,0,3,5,7,11,0,2,4] [] [] t190365 = true := by
  dsimp only [t190365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211284_ok,t211285_ok,t211286_ok]
  decide +kernel
def t190364 : CertTree := (.branch false t211281 [(6,t211282),(7,t211283)])
theorem t190364_ok : checkTreeNode 11 72 13 [1,9,11,3,5,7,0,0,2,4] [] [] t190364 = true := by
  dsimp only [t190364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211281_ok,t211282_ok,t211283_ok]
  decide +kernel
def t190363 : CertTree := (.conflictDup 4 6 7 10)
theorem t190363_ok : checkTreeNode 11 72 13 [1,0,7,3,5,12,9,11,2,4] [] [] t190363 = true := by
  decide +kernel
def t190362 : CertTree := (.conflictDup 0 2 7 9)
theorem t190362_ok : checkTreeNode 11 72 13 [1,12,7,3,5,0,9,11,2,4] [] [] t190362 = true := by
  decide +kernel
def t190361 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t190361_ok : checkTreeNode 11 72 13 [1,0,7,3,5,0,9,11,2,4] [12] [] t190361 = true := by
  decide +kernel
def t190360 : CertTree := (.branch false t211279 [(1,t211280)])
theorem t190360_ok : checkTreeNode 11 72 13 [1,0,7,3,5,11,9,12,2,4] [] [] t190360 = true := by
  dsimp only [t190360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211279_ok,t211280_ok]
  decide +kernel
def t190359 : CertTree := (.conflictDup 0 3 5 7)
theorem t190359_ok : checkTreeNode 11 72 13 [1,12,7,3,5,11,9,0,2,4] [] [] t190359 = true := by
  decide +kernel
def t190358 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190358_ok : checkTreeNode 11 72 13 [1,0,7,3,5,11,9,0,2,4] [12] [] t190358 = true := by
  decide +kernel
def t190357 : CertTree := (.conflictDup 4 6 7 9)
theorem t190357_ok : checkTreeNode 11 72 13 [1,0,7,3,5,9,11,12,2,4] [] [] t190357 = true := by
  decide +kernel
def t190356 : CertTree := (.conflictDup 0 3 5 7)
theorem t190356_ok : checkTreeNode 11 72 13 [1,12,7,3,5,9,11,0,2,4] [] [] t190356 = true := by
  decide +kernel
def t190355 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190355_ok : checkTreeNode 11 72 13 [1,0,7,3,5,9,11,0,2,4] [12] [] t190355 = true := by
  decide +kernel
def t160654 : CertTree := (.branch false t190395 [(1,t190396),(4,t190397)])
theorem t160654_ok : checkTreeNode 11 72 12 [1,0,8,3,0,5,10,7,2,4] [] [] t160654 = true := by
  dsimp only [t160654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190395_ok,t190396_ok,t190397_ok]
  decide +kernel
def t160653 : CertTree := (.advance 5 7 t190394)
theorem t160653_ok : checkTreeNode 11 72 12 [1,9,0,3,8,5,7,0,2,4] [] [] t160653 = true := by
  dsimp only [t160653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190394_ok]
  decide +kernel
def t160652 : CertTree := (.advance 5 7 t190393)
theorem t160652_ok : checkTreeNode 11 72 12 [1,9,8,3,0,5,7,0,2,4] [] [] t160652 = true := by
  dsimp only [t160652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190393_ok]
  decide +kernel
def t160651 : CertTree := (.conflictDup 3 5 7 9)
theorem t160651_ok : checkTreeNode 11 72 12 [1,8,0,3,10,5,7,11,2,4] [] [] t160651 = true := by
  decide +kernel
def t160650 : CertTree := (.conflictDup 1 4 4 7)
theorem t160650_ok : checkTreeNode 11 72 12 [1,8,11,3,10,5,7,0,2,4] [] [] t160650 = true := by
  decide +kernel
def t160649 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t160649_ok : checkTreeNode 11 72 12 [1,8,0,3,10,5,7,0,2,4] [11] [] t160649 = true := by
  decide +kernel
def t160648 : CertTree := (.conflictDup 2 4 7 9)
theorem t160648_ok : checkTreeNode 11 72 12 [1,8,10,3,0,5,7,11,2,4] [] [] t160648 = true := by
  decide +kernel
def t160647 : CertTree := (.conflictDup 0 3 3 6)
theorem t160647_ok : checkTreeNode 11 72 12 [1,8,10,3,11,5,7,0,2,4] [] [] t160647 = true := by
  decide +kernel
def t160646 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t160646_ok : checkTreeNode 11 72 12 [1,8,10,3,0,5,7,0,2,4] [11] [] t160646 = true := by
  decide +kernel
def t160645 : CertTree := (.advance 4 6 t190392)
theorem t160645_ok : checkTreeNode 11 72 12 [1,0,8,3,7,5,9,0,2,4] [] [] t160645 = true := by
  dsimp only [t160645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190392_ok]
  decide +kernel
def t160644 : CertTree := (.advance 4 6 t190391)
theorem t160644_ok : checkTreeNode 11 72 12 [1,8,0,3,7,5,0,11,2,4] [] [] t160644 = true := by
  dsimp only [t160644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190391_ok]
  decide +kernel
def t160643 : CertTree := (.advance 4 6 t190390)
theorem t160643_ok : checkTreeNode 11 72 12 [1,8,0,3,7,5,11,0,2,4] [] [] t160643 = true := by
  dsimp only [t160643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190390_ok]
  decide +kernel
def t160642 : CertTree := (.advance 4 6 t190389)
theorem t160642_ok : checkTreeNode 11 72 12 [1,8,11,3,7,5,0,0,2,4] [] [] t160642 = true := by
  dsimp only [t160642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190389_ok]
  decide +kernel
def t160641 : CertTree := (.dual 2 [(1,p 0x4c739c20c6),(1,p 0x39ce)] [])
theorem t160641_ok : checkTreeNode 11 72 12 [1,8,0,3,7,5,0,0,2,4] [11] [] t160641 = true := by
  decide +kernel
def t160640 : CertTree := (.conflictDup 3 6 7 10)
theorem t160640_ok : checkTreeNode 11 72 12 [1,0,7,3,9,5,8,11,2,4] [] [] t160640 = true := by
  decide +kernel
def t160639 : CertTree := (.conflictDup 0 4 4 7)
theorem t160639_ok : checkTreeNode 11 72 12 [1,11,7,3,9,5,8,0,2,4] [] [] t160639 = true := by
  decide +kernel
def t160638 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160638_ok : checkTreeNode 11 72 12 [1,0,7,3,9,5,8,0,2,4] [11] [] t160638 = true := by
  decide +kernel
def t160637 : CertTree := (.branch false t190386 [(1,t190387),(7,t190388)])
theorem t160637_ok : checkTreeNode 11 72 12 [1,0,7,3,8,5,9,0,2,4] [] [] t160637 = true := by
  dsimp only [t160637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190386_ok,t190387_ok,t190388_ok]
  decide +kernel
def t160636 : CertTree := (.branch false t190383 [(4,t190384),(6,t190385)])
theorem t160636_ok : checkTreeNode 11 72 12 [1,8,7,3,0,5,0,11,2,4] [] [] t160636 = true := by
  dsimp only [t160636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190383_ok,t190384_ok,t190385_ok]
  decide +kernel
def t160635 : CertTree := (.conflictDup 0 3 5 7)
theorem t160635_ok : checkTreeNode 11 72 12 [1,8,7,3,0,5,11,0,2,4] [] [] t160635 = true := by
  decide +kernel
def t160634 : CertTree := (.conflictDup 0 3 4 6)
theorem t160634_ok : checkTreeNode 11 72 12 [1,8,7,3,11,5,0,0,2,4] [] [] t160634 = true := by
  decide +kernel
def t160633 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t160633_ok : checkTreeNode 11 72 12 [1,8,7,3,0,5,0,0,2,4] [11] [] t160633 = true := by
  decide +kernel
def t160632 : CertTree := (.branch false t190380 [(4,t190381),(6,t190382)])
theorem t160632_ok : checkTreeNode 11 72 12 [1,7,10,3,0,5,0,9,2,4] [] [] t160632 = true := by
  dsimp only [t160632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190380_ok,t190381_ok,t190382_ok]
  decide +kernel
def t160631 : CertTree := (.conflictDup 4 6 7 10)
theorem t160631_ok : checkTreeNode 11 72 12 [1,7,0,3,11,5,9,10,2,4] [] [] t160631 = true := by
  decide +kernel
def t160630 : CertTree := (.conflictDup 1 4 6 9)
theorem t160630_ok : checkTreeNode 11 72 12 [1,7,11,3,0,5,9,10,2,4] [] [] t160630 = true := by
  decide +kernel
def t160629 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t160629_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,9,10,2,4] [11] [] t160629 = true := by
  decide +kernel
def t160628 : CertTree := (.conflictDup 3 5 7 9)
theorem t160628_ok : checkTreeNode 11 72 12 [1,7,0,3,10,5,9,11,2,4] [] [] t160628 = true := by
  decide +kernel
def t160627 : CertTree := (.conflictDup 2 4 5 7)
theorem t160627_ok : checkTreeNode 11 72 12 [1,7,11,3,10,5,9,0,2,4] [] [] t160627 = true := by
  decide +kernel
def t160626 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t160626_ok : checkTreeNode 11 72 12 [1,7,0,3,10,5,9,0,2,4] [11] [] t160626 = true := by
  decide +kernel
def t160625 : CertTree := (.conflictDup 1 3 7 10)
theorem t160625_ok : checkTreeNode 11 72 12 [1,7,10,3,0,5,9,11,2,4] [] [] t160625 = true := by
  decide +kernel
def t160624 : CertTree := (.conflictDup 3 5 5 7)
theorem t160624_ok : checkTreeNode 11 72 12 [1,7,10,3,11,5,9,0,2,4] [] [] t160624 = true := by
  decide +kernel
def t160623 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t160623_ok : checkTreeNode 11 72 12 [1,7,10,3,0,5,9,0,2,4] [11] [] t160623 = true := by
  decide +kernel
def t160622 : CertTree := (.conflictDup 3 6 7 10)
theorem t160622_ok : checkTreeNode 11 72 12 [1,7,0,3,9,5,10,11,2,4] [] [] t160622 = true := by
  decide +kernel
def t160621 : CertTree := (.conflictDup 2 4 4 6)
theorem t160621_ok : checkTreeNode 11 72 12 [1,7,11,3,9,5,10,0,2,4] [] [] t160621 = true := by
  decide +kernel
def t160620 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t160620_ok : checkTreeNode 11 72 12 [1,7,0,3,9,5,10,0,2,4] [11] [] t160620 = true := by
  decide +kernel
def t160619 : CertTree := (.conflictDup 0 3 7 10)
theorem t160619_ok : checkTreeNode 11 72 12 [1,7,9,3,0,5,10,11,2,4] [] [] t160619 = true := by
  decide +kernel
def t160618 : CertTree := (.conflictDup 1 3 4 6)
theorem t160618_ok : checkTreeNode 11 72 12 [1,7,9,3,11,5,10,0,2,4] [] [] t160618 = true := by
  decide +kernel
def t160617 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t160617_ok : checkTreeNode 11 72 12 [1,7,9,3,0,5,10,0,2,4] [11] [] t160617 = true := by
  decide +kernel
def t160616 : CertTree := (.conflictDup 3 6 6 9)
theorem t160616_ok : checkTreeNode 11 72 12 [1,0,0,3,5,11,10,7,2,4] [] [] t160616 = true := by
  decide +kernel
def t160615 : CertTree := (.conflictDup 2 5 6 9)
theorem t160615_ok : checkTreeNode 11 72 12 [1,0,11,3,5,0,10,7,2,4] [] [] t160615 = true := by
  decide +kernel
def t160614 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t160614_ok : checkTreeNode 11 72 12 [1,11,0,3,5,0,10,7,2,4] [] [] t160614 = true := by
  decide +kernel
def t160613 : CertTree := (.dual 10004 [(78,p 0xa92628931069a2882),(310,p 0x98e62863105922082),(620,p 0x98c62863105922082),(310,p 0x88c62863105922082),(232,p 0x68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t160613_ok : checkTreeNode 11 72 12 [1,0,0,3,5,0,10,7,2,4] [11] [] t160613 = true := by
  decide +kernel
def t160612 : CertTree := (.conflictDup 3 6 6 8)
theorem t160612_ok : checkTreeNode 11 72 12 [1,0,0,3,5,10,11,7,2,4] [] [] t160612 = true := by
  decide +kernel
def t160611 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t160611_ok : checkTreeNode 11 72 12 [1,0,11,3,5,10,0,7,2,4] [] [] t160611 = true := by
  decide +kernel
def t160610 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t160610_ok : checkTreeNode 11 72 12 [1,11,0,3,5,10,0,7,2,4] [] [] t160610 = true := by
  decide +kernel
def t160609 : CertTree := (.dual 2 [(1,p 0x48a1082)] [])
theorem t160609_ok : checkTreeNode 11 72 12 [1,0,0,3,5,10,0,7,2,4] [11] [] t160609 = true := by
  decide +kernel
def t160608 : CertTree := (.conflictDup 3 6 7 10)
theorem t160608_ok : checkTreeNode 11 72 12 [1,0,10,3,5,9,7,11,2,4] [] [] t160608 = true := by
  decide +kernel
def t160607 : CertTree := (.conflictDup 1 3 4 7)
theorem t160607_ok : checkTreeNode 11 72 12 [1,11,10,3,5,9,7,0,2,4] [] [] t160607 = true := by
  decide +kernel
def t160606 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160606_ok : checkTreeNode 11 72 12 [1,0,10,3,5,9,7,0,2,4] [11] [] t160606 = true := by
  decide +kernel
def t160605 : CertTree := (.branch false t190377 [(2,t190378),(7,t190379)])
theorem t160605_ok : checkTreeNode 11 72 12 [1,10,0,3,5,9,7,0,2,4] [] [] t160605 = true := by
  dsimp only [t160605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190377_ok,t190378_ok,t190379_ok]
  decide +kernel
def t160604 : CertTree := (.advance 2 4 t190376)
theorem t160604_ok : checkTreeNode 11 72 12 [1,10,9,3,5,0,7,0,2,4] [] [] t160604 = true := by
  dsimp only [t160604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190376_ok]
  decide +kernel
def t160603 : CertTree := (.branch false t190373 [(2,t190374),(5,t190375)])
theorem t160603_ok : checkTreeNode 11 72 12 [1,9,0,3,5,0,7,11,2,4] [] [] t160603 = true := by
  dsimp only [t160603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190373_ok,t190374_ok,t190375_ok]
  decide +kernel
def t160602 : CertTree := (.branch false t190370 [(2,t190371),(7,t190372)])
theorem t160602_ok : checkTreeNode 11 72 12 [1,9,0,3,5,11,7,0,2,4] [] [] t160602 = true := by
  dsimp only [t160602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190370_ok,t190371_ok,t190372_ok]
  decide +kernel
def t160601 : CertTree := (.branch false t190367 [(5,t190368),(7,t190369)])
theorem t160601_ok : checkTreeNode 11 72 12 [1,9,11,3,5,0,7,0,2,4] [] [] t160601 = true := by
  dsimp only [t160601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190367_ok,t190368_ok,t190369_ok]
  decide +kernel
def t160600 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t160600_ok : checkTreeNode 11 72 12 [1,9,0,3,5,0,7,0,2,4] [11] [] t160600 = true := by
  decide +kernel
def t160599 : CertTree := (.conflictDup 2 4 7 9)
theorem t160599_ok : checkTreeNode 11 72 12 [1,0,10,3,5,7,9,11,2,4] [] [] t160599 = true := by
  decide +kernel
def t160598 : CertTree := (.conflictDup 1 3 4 7)
theorem t160598_ok : checkTreeNode 11 72 12 [1,11,10,3,5,7,9,0,2,4] [] [] t160598 = true := by
  decide +kernel
def t160597 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160597_ok : checkTreeNode 11 72 12 [1,0,10,3,5,7,9,0,2,4] [11] [] t160597 = true := by
  decide +kernel
def t160596 : CertTree := (.advance 4 6 t190366)
theorem t160596_ok : checkTreeNode 11 72 12 [1,10,0,3,5,7,9,0,2,4] [] [] t160596 = true := by
  dsimp only [t160596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190366_ok]
  decide +kernel
def t160595 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t160595_ok : checkTreeNode 11 72 12 [1,9,0,3,5,7,0,11,2,4] [] [] t160595 = true := by
  decide +kernel
def t160594 : CertTree := (.advance 4 6 t190365)
theorem t160594_ok : checkTreeNode 11 72 12 [1,9,0,3,5,7,11,0,2,4] [] [] t160594 = true := by
  dsimp only [t160594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190365_ok]
  decide +kernel
def t160593 : CertTree := (.advance 4 6 t190364)
theorem t160593_ok : checkTreeNode 11 72 12 [1,9,11,3,5,7,0,0,2,4] [] [] t160593 = true := by
  dsimp only [t160593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190364_ok]
  decide +kernel
def t160592 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t160592_ok : checkTreeNode 11 72 12 [1,9,0,3,5,7,0,0,2,4] [11] [] t160592 = true := by
  decide +kernel
def t160591 : CertTree := (.branch false t190361 [(1,t190362),(5,t190363)])
theorem t160591_ok : checkTreeNode 11 72 12 [1,0,7,3,5,0,9,11,2,4] [] [] t160591 = true := by
  dsimp only [t160591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190361_ok,t190362_ok,t190363_ok]
  decide +kernel
def t160590 : CertTree := (.branch false t190358 [(1,t190359),(7,t190360)])
theorem t160590_ok : checkTreeNode 11 72 12 [1,0,7,3,5,11,9,0,2,4] [] [] t160590 = true := by
  dsimp only [t160590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190358_ok,t190359_ok,t190360_ok]
  decide +kernel
def t160589 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t160589_ok : checkTreeNode 11 72 12 [1,11,7,3,5,0,9,0,2,4] [] [] t160589 = true := by
  decide +kernel
def t160588 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t160588_ok : checkTreeNode 11 72 12 [1,0,7,3,5,0,9,0,2,4] [11] [] t160588 = true := by
  decide +kernel
def t160587 : CertTree := (.conflictDup 3 6 7 10)
theorem t160587_ok : checkTreeNode 11 72 12 [1,0,7,3,5,9,0,11,2,4] [] [] t160587 = true := by
  decide +kernel
def t160586 : CertTree := (.branch false t190355 [(1,t190356),(7,t190357)])
theorem t160586_ok : checkTreeNode 11 72 12 [1,0,7,3,5,9,11,0,2,4] [] [] t160586 = true := by
  dsimp only [t160586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190355_ok,t190356_ok,t190357_ok]
  decide +kernel
def t160585 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t160585_ok : checkTreeNode 11 72 12 [1,11,7,3,5,9,0,0,2,4] [] [] t160585 = true := by
  decide +kernel
def t160584 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t160584_ok : checkTreeNode 11 72 12 [1,0,7,3,5,9,0,0,2,4] [11] [] t160584 = true := by
  decide +kernel
def t124338 : CertTree := (.advance 2 4 t160654)
theorem t124338_ok : checkTreeNode 11 72 11 [1,0,8,3,0,5,10,7,2,4] [] [] t124338 = true := by
  dsimp only [t124338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160654_ok]
  decide +kernel
def t124337 : CertTree := (.conflictDup 3 5 7 10)
theorem t124337_ok : checkTreeNode 11 72 11 [1,0,8,3,10,5,0,7,2,4] [] [] t124337 = true := by
  decide +kernel
def t124336 : CertTree := (.conflictDup 0 2 2 4)
theorem t124336_ok : checkTreeNode 11 72 11 [1,10,8,3,0,5,0,7,2,4] [] [] t124336 = true := by
  decide +kernel
def t124335 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124335_ok : checkTreeNode 11 72 11 [1,0,8,3,0,5,0,7,2,4] [10] [] t124335 = true := by
  decide +kernel
def t124334 : CertTree := (.advance 3 5 t160653)
theorem t124334_ok : checkTreeNode 11 72 11 [1,9,0,3,8,5,7,0,2,4] [] [] t124334 = true := by
  dsimp only [t124334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160653_ok]
  decide +kernel
def t124333 : CertTree := (.advance 2 4 t160652)
theorem t124333_ok : checkTreeNode 11 72 11 [1,9,8,3,0,5,7,0,2,4] [] [] t124333 = true := by
  dsimp only [t124333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160652_ok]
  decide +kernel
def t124332 : CertTree := (.conflictDup 5 7 7 9)
theorem t124332_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,7,10,2,4] [] [] t124332 = true := by
  decide +kernel
def t124331 : CertTree := (.branch false t160649 [(2,t160650),(7,t160651)])
theorem t124331_ok : checkTreeNode 11 72 11 [1,8,0,3,10,5,7,0,2,4] [] [] t124331 = true := by
  dsimp only [t124331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160649_ok,t160650_ok,t160651_ok]
  decide +kernel
def t124330 : CertTree := (.branch false t160646 [(4,t160647),(7,t160648)])
theorem t124330_ok : checkTreeNode 11 72 11 [1,8,10,3,0,5,7,0,2,4] [] [] t124330 = true := by
  dsimp only [t124330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160646_ok,t160647_ok,t160648_ok]
  decide +kernel
def t124329 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t124329_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,7,0,2,4] [10] [] t124329 = true := by
  decide +kernel
def t124328 : CertTree := (.advance 2 4 t160645)
theorem t124328_ok : checkTreeNode 11 72 11 [1,0,8,3,7,5,9,0,2,4] [] [] t124328 = true := by
  dsimp only [t124328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160645_ok]
  decide +kernel
def t124327 : CertTree := (.branch false t160641 [(2,t160642),(6,t160643),(7,t160644)])
theorem t124327_ok : checkTreeNode 11 72 11 [1,8,0,3,7,5,0,0,2,4] [] [] t124327 = true := by
  dsimp only [t124327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160641_ok,t160642_ok,t160643_ok,t160644_ok]
  decide +kernel
def t124326 : CertTree := (.branch false t160638 [(1,t160639),(7,t160640)])
theorem t124326_ok : checkTreeNode 11 72 11 [1,0,7,3,9,5,8,0,2,4] [] [] t124326 = true := by
  dsimp only [t124326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160638_ok,t160639_ok,t160640_ok]
  decide +kernel
def t124325 : CertTree := (.advance 3 5 t160637)
theorem t124325_ok : checkTreeNode 11 72 11 [1,0,7,3,8,5,9,0,2,4] [] [] t124325 = true := by
  dsimp only [t124325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160637_ok]
  decide +kernel
def t124324 : CertTree := (.branch false t160633 [(4,t160634),(6,t160635),(7,t160636)])
theorem t124324_ok : checkTreeNode 11 72 11 [1,8,7,3,0,5,0,0,2,4] [] [] t124324 = true := by
  dsimp only [t124324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160633_ok,t160634_ok,t160635_ok,t160636_ok]
  decide +kernel
def t124323 : CertTree := (.conflictDup 5 7 7 10)
theorem t124323_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,10,9,2,4] [] [] t124323 = true := by
  decide +kernel
def t124322 : CertTree := (.conflictDup 4 6 7 10)
theorem t124322_ok : checkTreeNode 11 72 11 [1,7,0,3,10,5,0,9,2,4] [] [] t124322 = true := by
  decide +kernel
def t124321 : CertTree := (.advance 7 9 t160632)
theorem t124321_ok : checkTreeNode 11 72 11 [1,7,10,3,0,5,0,9,2,4] [] [] t124321 = true := by
  dsimp only [t124321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160632_ok]
  decide +kernel
def t124320 : CertTree := (.dual 9999 [(833,p 0x1524e61e31482c418820c2),(417,p 0x131ce61a314824418820c2),(833,p 0x1e39cc34629020c6)] [])
theorem t124320_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,0,9,2,4] [10] [] t124320 = true := by
  decide +kernel
def t124319 : CertTree := (.branch false t160629 [(2,t160630),(4,t160631)])
theorem t124319_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,9,10,2,4] [] [] t124319 = true := by
  dsimp only [t124319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160629_ok,t160630_ok,t160631_ok]
  decide +kernel
def t124318 : CertTree := (.branch false t160626 [(2,t160627),(7,t160628)])
theorem t124318_ok : checkTreeNode 11 72 11 [1,7,0,3,10,5,9,0,2,4] [] [] t124318 = true := by
  dsimp only [t124318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160626_ok,t160627_ok,t160628_ok]
  decide +kernel
def t124317 : CertTree := (.branch false t160623 [(4,t160624),(7,t160625)])
theorem t124317_ok : checkTreeNode 11 72 11 [1,7,10,3,0,5,9,0,2,4] [] [] t124317 = true := by
  dsimp only [t124317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160623_ok,t160624_ok,t160625_ok]
  decide +kernel
def t124316 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t124316_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,9,0,2,4] [10] [] t124316 = true := by
  decide +kernel
def t124315 : CertTree := (.conflictDup 3 5 7 9)
theorem t124315_ok : checkTreeNode 11 72 11 [1,7,0,3,9,5,0,10,2,4] [] [] t124315 = true := by
  decide +kernel
def t124314 : CertTree := (.branch false t160620 [(2,t160621),(7,t160622)])
theorem t124314_ok : checkTreeNode 11 72 11 [1,7,0,3,9,5,10,0,2,4] [] [] t124314 = true := by
  dsimp only [t124314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160620_ok,t160621_ok,t160622_ok]
  decide +kernel
def t124313 : CertTree := (.conflictDup 1 3 3 6)
theorem t124313_ok : checkTreeNode 11 72 11 [1,7,10,3,9,5,0,0,2,4] [] [] t124313 = true := by
  decide +kernel
def t124312 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x133c739818c6)] [])
theorem t124312_ok : checkTreeNode 11 72 11 [1,7,0,3,9,5,0,0,2,4] [10] [] t124312 = true := by
  decide +kernel
def t124311 : CertTree := (.conflictDup 1 3 7 10)
theorem t124311_ok : checkTreeNode 11 72 11 [1,7,9,3,0,5,0,10,2,4] [] [] t124311 = true := by
  decide +kernel
def t124310 : CertTree := (.branch false t160617 [(4,t160618),(7,t160619)])
theorem t124310_ok : checkTreeNode 11 72 11 [1,7,9,3,0,5,10,0,2,4] [] [] t124310 = true := by
  dsimp only [t124310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160617_ok,t160618_ok,t160619_ok]
  decide +kernel
def t124309 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t124309_ok : checkTreeNode 11 72 11 [1,7,9,3,10,5,0,0,2,4] [] [] t124309 = true := by
  decide +kernel
def t124308 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t124308_ok : checkTreeNode 11 72 11 [1,7,9,3,0,5,0,0,2,4] [10] [] t124308 = true := by
  decide +kernel
def t124307 : CertTree := (.branch false t160613 [(1,t160614),(2,t160615),(5,t160616)])
theorem t124307_ok : checkTreeNode 11 72 11 [1,0,0,3,5,0,10,7,2,4] [] [] t124307 = true := by
  dsimp only [t124307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160613_ok,t160614_ok,t160615_ok,t160616_ok]
  decide +kernel
def t124306 : CertTree := (.branch false t160609 [(1,t160610),(2,t160611),(6,t160612)])
theorem t124306_ok : checkTreeNode 11 72 11 [1,0,0,3,5,10,0,7,2,4] [] [] t124306 = true := by
  dsimp only [t124306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160609_ok,t160610_ok,t160611_ok,t160612_ok]
  decide +kernel
def t124305 : CertTree := (.conflictDup 2 4 7 10)
theorem t124305_ok : checkTreeNode 11 72 11 [1,0,10,3,5,0,0,7,2,4] [] [] t124305 = true := by
  decide +kernel
def t124304 : CertTree := (.dual 2 [(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t124304_ok : checkTreeNode 11 72 11 [1,10,0,3,5,0,0,7,2,4] [] [] t124304 = true := by
  decide +kernel
def t124303 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t124303_ok : checkTreeNode 11 72 11 [1,0,0,3,5,0,0,7,2,4] [10] [] t124303 = true := by
  decide +kernel
def t124302 : CertTree := (.conflictDup 4 6 7 10)
theorem t124302_ok : checkTreeNode 11 72 11 [1,0,0,3,5,10,7,9,2,4] [] [] t124302 = true := by
  decide +kernel
def t124301 : CertTree := (.conflictDup 2 5 6 9)
theorem t124301_ok : checkTreeNode 11 72 11 [1,0,10,3,5,0,7,9,2,4] [] [] t124301 = true := by
  decide +kernel
def t124300 : CertTree := (.conflictDup 0 2 7 9)
theorem t124300_ok : checkTreeNode 11 72 11 [1,10,0,3,5,0,7,9,2,4] [] [] t124300 = true := by
  decide +kernel
def t124299 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t124299_ok : checkTreeNode 11 72 11 [1,0,0,3,5,0,7,9,2,4] [10] [] t124299 = true := by
  decide +kernel
def t124298 : CertTree := (.conflictDup 5 7 7 10)
theorem t124298_ok : checkTreeNode 11 72 11 [1,0,0,3,5,9,7,10,2,4] [] [] t124298 = true := by
  decide +kernel
def t124297 : CertTree := (.branch false t160606 [(1,t160607),(7,t160608)])
theorem t124297_ok : checkTreeNode 11 72 11 [1,0,10,3,5,9,7,0,2,4] [] [] t124297 = true := by
  dsimp only [t124297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160606_ok,t160607_ok,t160608_ok]
  decide +kernel
def t124296 : CertTree := (.advance 0 2 t160605)
theorem t124296_ok : checkTreeNode 11 72 11 [1,10,0,3,5,9,7,0,2,4] [] [] t124296 = true := by
  dsimp only [t124296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160605_ok]
  decide +kernel
def t124295 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t124295_ok : checkTreeNode 11 72 11 [1,0,0,3,5,9,7,0,2,4] [10] [] t124295 = true := by
  decide +kernel
def t124294 : CertTree := (.conflictDup 2 4 7 9)
theorem t124294_ok : checkTreeNode 11 72 11 [1,0,9,3,5,0,7,10,2,4] [] [] t124294 = true := by
  decide +kernel
def t124293 : CertTree := (.conflictDup 2 5 5 7)
theorem t124293_ok : checkTreeNode 11 72 11 [1,0,9,3,5,10,7,0,2,4] [] [] t124293 = true := by
  decide +kernel
def t124292 : CertTree := (.advance 0 2 t160604)
theorem t124292_ok : checkTreeNode 11 72 11 [1,10,9,3,5,0,7,0,2,4] [] [] t124292 = true := by
  dsimp only [t124292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160604_ok]
  decide +kernel
def t124291 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124291_ok : checkTreeNode 11 72 11 [1,0,9,3,5,0,7,0,2,4] [10] [] t124291 = true := by
  decide +kernel
def t124290 : CertTree := (.branch false t160600 [(2,t160601),(5,t160602),(7,t160603)])
theorem t124290_ok : checkTreeNode 11 72 11 [1,9,0,3,5,0,7,0,2,4] [] [] t124290 = true := by
  dsimp only [t124290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160600_ok,t160601_ok,t160602_ok,t160603_ok]
  decide +kernel
def t124289 : CertTree := (.conflictDup 5 7 7 10)
theorem t124289_ok : checkTreeNode 11 72 11 [1,0,0,3,5,7,9,10,2,4] [] [] t124289 = true := by
  decide +kernel
def t124288 : CertTree := (.branch false t160597 [(1,t160598),(7,t160599)])
theorem t124288_ok : checkTreeNode 11 72 11 [1,0,10,3,5,7,9,0,2,4] [] [] t124288 = true := by
  dsimp only [t124288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160597_ok,t160598_ok,t160599_ok]
  decide +kernel
def t124287 : CertTree := (.advance 0 2 t160596)
theorem t124287_ok : checkTreeNode 11 72 11 [1,10,0,3,5,7,9,0,2,4] [] [] t124287 = true := by
  dsimp only [t124287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160596_ok]
  decide +kernel
def t124286 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t124286_ok : checkTreeNode 11 72 11 [1,0,0,3,5,7,9,0,2,4] [10] [] t124286 = true := by
  decide +kernel
def t124285 : CertTree := (.branch false t160592 [(2,t160593),(6,t160594),(7,t160595)])
theorem t124285_ok : checkTreeNode 11 72 11 [1,9,0,3,5,7,0,0,2,4] [] [] t124285 = true := by
  dsimp only [t124285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160592_ok,t160593_ok,t160594_ok,t160595_ok]
  decide +kernel
def t124284 : CertTree := (.branch false t160588 [(1,t160589),(5,t160590),(7,t160591)])
theorem t124284_ok : checkTreeNode 11 72 11 [1,0,7,3,5,0,9,0,2,4] [] [] t124284 = true := by
  dsimp only [t124284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160588_ok,t160589_ok,t160590_ok,t160591_ok]
  decide +kernel
def t124283 : CertTree := (.branch false t160584 [(1,t160585),(6,t160586),(7,t160587)])
theorem t124283_ok : checkTreeNode 11 72 11 [1,0,7,3,5,9,0,0,2,4] [] [] t124283 = true := by
  dsimp only [t124283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160584_ok,t160585_ok,t160586_ok,t160587_ok]
  decide +kernel
def t85461 : CertTree := (.branch false t124335 [(1,t124336),(4,t124337),(6,t124338)])
theorem t85461_ok : checkTreeNode 11 72 10 [1,0,8,3,0,5,0,7,2,4] [] [] t85461 = true := by
  dsimp only [t85461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124335_ok,t124336_ok,t124337_ok,t124338_ok]
  decide +kernel
def t85460 : CertTree := (.conflictDup 3 5 7 9)
theorem t85460_ok : checkTreeNode 11 72 10 [1,0,0,3,8,5,7,9,2,4] [] [] t85460 = true := by
  decide +kernel
def t85459 : CertTree := (.conflictDup 2 4 5 7)
theorem t85459_ok : checkTreeNode 11 72 10 [1,0,9,3,8,5,7,0,2,4] [] [] t85459 = true := by
  decide +kernel
def t85458 : CertTree := (.advance 0 2 t124334)
theorem t85458_ok : checkTreeNode 11 72 10 [1,9,0,3,8,5,7,0,2,4] [] [] t85458 = true := by
  dsimp only [t85458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124334_ok]
  decide +kernel
def t85457 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85457_ok : checkTreeNode 11 72 10 [1,0,0,3,8,5,7,0,2,4] [9] [] t85457 = true := by
  decide +kernel
def t85456 : CertTree := (.conflictDup 2 4 7 9)
theorem t85456_ok : checkTreeNode 11 72 10 [1,0,8,3,0,5,7,9,2,4] [] [] t85456 = true := by
  decide +kernel
def t85455 : CertTree := (.conflictDup 3 5 5 7)
theorem t85455_ok : checkTreeNode 11 72 10 [1,0,8,3,9,5,7,0,2,4] [] [] t85455 = true := by
  decide +kernel
def t85454 : CertTree := (.advance 0 2 t124333)
theorem t85454_ok : checkTreeNode 11 72 10 [1,9,8,3,0,5,7,0,2,4] [] [] t85454 = true := by
  dsimp only [t85454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124333_ok]
  decide +kernel
def t85453 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85453_ok : checkTreeNode 11 72 10 [1,0,8,3,0,5,7,0,2,4] [9] [] t85453 = true := by
  decide +kernel
def t85452 : CertTree := (.branch false t124329 [(2,t124330),(4,t124331),(7,t124332)])
theorem t85452_ok : checkTreeNode 11 72 10 [1,8,0,3,0,5,7,0,2,4] [] [] t85452 = true := by
  dsimp only [t85452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124329_ok,t124330_ok,t124331_ok,t124332_ok]
  decide +kernel
def t85451 : CertTree := (.conflictDup 3 6 7 10)
theorem t85451_ok : checkTreeNode 11 72 10 [1,0,0,3,7,5,8,9,2,4] [] [] t85451 = true := by
  decide +kernel
def t85450 : CertTree := (.conflictDup 2 4 4 6)
theorem t85450_ok : checkTreeNode 11 72 10 [1,0,9,3,7,5,8,0,2,4] [] [] t85450 = true := by
  decide +kernel
def t85449 : CertTree := (.conflictDup 0 2 3 5)
theorem t85449_ok : checkTreeNode 11 72 10 [1,9,0,3,7,5,8,0,2,4] [] [] t85449 = true := by
  decide +kernel
def t85448 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85448_ok : checkTreeNode 11 72 10 [1,0,0,3,7,5,8,0,2,4] [9] [] t85448 = true := by
  decide +kernel
def t85447 : CertTree := (.conflictDup 3 6 7 10)
theorem t85447_ok : checkTreeNode 11 72 10 [1,0,8,3,7,5,0,9,2,4] [] [] t85447 = true := by
  decide +kernel
def t85446 : CertTree := (.advance 3 5 t124328)
theorem t85446_ok : checkTreeNode 11 72 10 [1,0,8,3,7,5,9,0,2,4] [] [] t85446 = true := by
  dsimp only [t85446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124328_ok]
  decide +kernel
def t85445 : CertTree := (.conflictDup 0 2 3 5)
theorem t85445_ok : checkTreeNode 11 72 10 [1,9,8,3,7,5,0,0,2,4] [] [] t85445 = true := by
  decide +kernel
def t85444 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85444_ok : checkTreeNode 11 72 10 [1,0,8,3,7,5,0,0,2,4] [9] [] t85444 = true := by
  decide +kernel
def t85443 : CertTree := (.advance 3 5 t124327)
theorem t85443_ok : checkTreeNode 11 72 10 [1,8,0,3,7,5,0,0,2,4] [] [] t85443 = true := by
  dsimp only [t85443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124327_ok]
  decide +kernel
def t85442 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t85442_ok : checkTreeNode 11 72 10 [1,0,7,3,0,5,8,9,2,4] [] [] t85442 = true := by
  decide +kernel
def t85441 : CertTree := (.advance 2 4 t124326)
theorem t85441_ok : checkTreeNode 11 72 10 [1,0,7,3,9,5,8,0,2,4] [] [] t85441 = true := by
  dsimp only [t85441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124326_ok]
  decide +kernel
def t85440 : CertTree := (.conflictDup 0 2 2 4)
theorem t85440_ok : checkTreeNode 11 72 10 [1,9,7,3,0,5,8,0,2,4] [] [] t85440 = true := by
  decide +kernel
def t85439 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85439_ok : checkTreeNode 11 72 10 [1,0,7,3,0,5,8,0,2,4] [9] [] t85439 = true := by
  decide +kernel
def t85438 : CertTree := (.conflictDup 3 5 7 9)
theorem t85438_ok : checkTreeNode 11 72 10 [1,0,7,3,8,5,0,9,2,4] [] [] t85438 = true := by
  decide +kernel
def t85437 : CertTree := (.advance 2 4 t124325)
theorem t85437_ok : checkTreeNode 11 72 10 [1,0,7,3,8,5,9,0,2,4] [] [] t85437 = true := by
  dsimp only [t85437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124325_ok]
  decide +kernel
def t85436 : CertTree := (.conflictDup 1 3 3 6)
theorem t85436_ok : checkTreeNode 11 72 10 [1,9,7,3,8,5,0,0,2,4] [] [] t85436 = true := by
  decide +kernel
def t85435 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85435_ok : checkTreeNode 11 72 10 [1,0,7,3,8,5,0,0,2,4] [9] [] t85435 = true := by
  decide +kernel
def t85434 : CertTree := (.advance 2 4 t124324)
theorem t85434_ok : checkTreeNode 11 72 10 [1,8,7,3,0,5,0,0,2,4] [] [] t85434 = true := by
  dsimp only [t85434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124324_ok]
  decide +kernel
def t85433 : CertTree := (.branch false t124320 [(2,t124321),(4,t124322),(6,t124323)])
theorem t85433_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,0,9,2,4] [] [] t85433 = true := by
  dsimp only [t85433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124320_ok,t124321_ok,t124322_ok,t124323_ok]
  decide +kernel
def t85432 : CertTree := (.branch false t124316 [(2,t124317),(4,t124318),(7,t124319)])
theorem t85432_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,9,0,2,4] [] [] t85432 = true := by
  dsimp only [t85432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124316_ok,t124317_ok,t124318_ok,t124319_ok]
  decide +kernel
def t85431 : CertTree := (.branch false t124312 [(2,t124313),(6,t124314),(7,t124315)])
theorem t85431_ok : checkTreeNode 11 72 10 [1,7,0,3,9,5,0,0,2,4] [] [] t85431 = true := by
  dsimp only [t85431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124312_ok,t124313_ok,t124314_ok,t124315_ok]
  decide +kernel
def t85430 : CertTree := (.branch false t124308 [(4,t124309),(6,t124310),(7,t124311)])
theorem t85430_ok : checkTreeNode 11 72 10 [1,7,9,3,0,5,0,0,2,4] [] [] t85430 = true := by
  dsimp only [t85430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124308_ok,t124309_ok,t124310_ok,t124311_ok]
  decide +kernel
def t85429 : CertTree := (.dual 11 [(1,p 0x55524e61e39482c418820c2),(1,p 0x54f1ce61a314824318818c2)] [])
theorem t85429_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,0,0,2,4] [9] [] t85429 = true := by
  decide +kernel
def t85428 : CertTree := (.branch false t124303 [(1,t124304),(2,t124305),(5,t124306),(6,t124307)])
theorem t85428_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,0,7,2,4] [] [] t85428 = true := by
  dsimp only [t85428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124303_ok,t124304_ok,t124305_ok,t124306_ok,t124307_ok]
  decide +kernel
def t85427 : CertTree := (.branch false t124299 [(1,t124300),(2,t124301),(5,t124302)])
theorem t85427_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,7,9,2,4] [] [] t85427 = true := by
  dsimp only [t85427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124299_ok,t124300_ok,t124301_ok,t124302_ok]
  decide +kernel
def t85426 : CertTree := (.branch false t124295 [(1,t124296),(2,t124297),(7,t124298)])
theorem t85426_ok : checkTreeNode 11 72 10 [1,0,0,3,5,9,7,0,2,4] [] [] t85426 = true := by
  dsimp only [t85426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124295_ok,t124296_ok,t124297_ok,t124298_ok]
  decide +kernel
def t85425 : CertTree := (.branch false t124291 [(1,t124292),(5,t124293),(7,t124294)])
theorem t85425_ok : checkTreeNode 11 72 10 [1,0,9,3,5,0,7,0,2,4] [] [] t85425 = true := by
  dsimp only [t85425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124291_ok,t124292_ok,t124293_ok,t124294_ok]
  decide +kernel
def t85424 : CertTree := (.advance 0 2 t124290)
theorem t85424_ok : checkTreeNode 11 72 10 [1,9,0,3,5,0,7,0,2,4] [] [] t85424 = true := by
  dsimp only [t85424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124290_ok]
  decide +kernel
def t85423 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t85423_ok : checkTreeNode 11 72 10 [1,0,0,3,5,0,7,0,2,4] [9] [] t85423 = true := by
  decide +kernel
def t85422 : CertTree := (.conflictDup 3 6 7 10)
theorem t85422_ok : checkTreeNode 11 72 10 [1,0,0,3,5,7,0,9,2,4] [] [] t85422 = true := by
  decide +kernel
def t85421 : CertTree := (.branch false t124286 [(1,t124287),(2,t124288),(7,t124289)])
theorem t85421_ok : checkTreeNode 11 72 10 [1,0,0,3,5,7,9,0,2,4] [] [] t85421 = true := by
  dsimp only [t85421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124286_ok,t124287_ok,t124288_ok,t124289_ok]
  decide +kernel
def t85420 : CertTree := (.conflictDup 2 4 4 6)
theorem t85420_ok : checkTreeNode 11 72 10 [1,0,9,3,5,7,0,0,2,4] [] [] t85420 = true := by
  decide +kernel
def t85419 : CertTree := (.advance 0 2 t124285)
theorem t85419_ok : checkTreeNode 11 72 10 [1,9,0,3,5,7,0,0,2,4] [] [] t85419 = true := by
  dsimp only [t85419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124285_ok]
  decide +kernel
def t85418 : CertTree := (.dual 8 [(1,p 0x2aa9073073945922082),(1,p 0x44739c38a1082)] [])
theorem t85418_ok : checkTreeNode 11 72 10 [1,0,0,3,5,7,0,0,2,4] [9] [] t85418 = true := by
  decide +kernel
def t85417 : CertTree := (.conflictDup 2 5 7 10)
theorem t85417_ok : checkTreeNode 11 72 10 [1,0,7,3,5,0,0,9,2,4] [] [] t85417 = true := by
  decide +kernel
def t85416 : CertTree := (.advance 2 4 t124284)
theorem t85416_ok : checkTreeNode 11 72 10 [1,0,7,3,5,0,9,0,2,4] [] [] t85416 = true := by
  dsimp only [t85416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124284_ok]
  decide +kernel
def t85415 : CertTree := (.advance 2 4 t124283)
theorem t85415_ok : checkTreeNode 11 72 10 [1,0,7,3,5,9,0,0,2,4] [] [] t85415 = true := by
  dsimp only [t85415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124283_ok]
  decide +kernel
def t85414 : CertTree := (.conflictDup 0 2 2 4)
theorem t85414_ok : checkTreeNode 11 72 10 [1,9,7,3,5,0,0,0,2,4] [] [] t85414 = true := by
  decide +kernel
def t85413 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t85413_ok : checkTreeNode 11 72 10 [1,0,7,3,5,0,0,0,2,4] [9] [] t85413 = true := by
  decide +kernel
def t51152 : CertTree := (.conflictDup 5 7 7 10)
theorem t51152_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,8,7,2,4] [] [] t51152 = true := by
  decide +kernel
def t51151 : CertTree := (.conflictDup 4 6 7 10)
theorem t51151_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,0,7,2,4] [] [] t51151 = true := by
  decide +kernel
def t51150 : CertTree := (.advance 7 9 t85461)
theorem t51150_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,0,7,2,4] [] [] t51150 = true := by
  dsimp only [t51150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85461_ok]
  decide +kernel
def t51149 : CertTree := (.conflictDup 0 2 7 9)
theorem t51149_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,0,7,2,4] [] [] t51149 = true := by
  decide +kernel
def t51148 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t51148_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,0,7,2,4] [8] [] t51148 = true := by
  decide +kernel
def t51147 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t51147_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,7,8,2,4] [] [] t51147 = true := by
  decide +kernel
def t51146 : CertTree := (.branch false t85457 [(1,t85458),(2,t85459),(7,t85460)])
theorem t51146_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,7,0,2,4] [] [] t51146 = true := by
  dsimp only [t51146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85457_ok,t85458_ok,t85459_ok,t85460_ok]
  decide +kernel
def t51145 : CertTree := (.branch false t85453 [(1,t85454),(4,t85455),(7,t85456)])
theorem t51145_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,7,0,2,4] [] [] t51145 = true := by
  dsimp only [t51145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85453_ok,t85454_ok,t85455_ok,t85456_ok]
  decide +kernel
def t51144 : CertTree := (.advance 0 2 t85452)
theorem t51144_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,7,0,2,4] [] [] t51144 = true := by
  dsimp only [t51144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85452_ok]
  decide +kernel
def t51143 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t51143_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,7,0,2,4] [8] [] t51143 = true := by
  decide +kernel
def t51142 : CertTree := (.conflictDup 3 5 7 9)
theorem t51142_ok : checkTreeNode 11 72 9 [1,0,0,3,7,5,0,8,2,4] [] [] t51142 = true := by
  decide +kernel
def t51141 : CertTree := (.branch false t85448 [(1,t85449),(2,t85450),(7,t85451)])
theorem t51141_ok : checkTreeNode 11 72 9 [1,0,0,3,7,5,8,0,2,4] [] [] t51141 = true := by
  dsimp only [t51141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85448_ok,t85449_ok,t85450_ok,t85451_ok]
  decide +kernel
def t51140 : CertTree := (.branch false t85444 [(1,t85445),(6,t85446),(7,t85447)])
theorem t51140_ok : checkTreeNode 11 72 9 [1,0,8,3,7,5,0,0,2,4] [] [] t51140 = true := by
  dsimp only [t51140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85444_ok,t85445_ok,t85446_ok,t85447_ok]
  decide +kernel
def t51139 : CertTree := (.advance 0 2 t85443)
theorem t51139_ok : checkTreeNode 11 72 9 [1,8,0,3,7,5,0,0,2,4] [] [] t51139 = true := by
  dsimp only [t51139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85443_ok]
  decide +kernel
def t51138 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t51138_ok : checkTreeNode 11 72 9 [1,0,0,3,7,5,0,0,2,4] [8] [] t51138 = true := by
  decide +kernel
def t51137 : CertTree := (.conflictDup 2 4 7 9)
theorem t51137_ok : checkTreeNode 11 72 9 [1,0,7,3,0,5,0,8,2,4] [] [] t51137 = true := by
  decide +kernel
def t51136 : CertTree := (.branch false t85439 [(1,t85440),(4,t85441),(7,t85442)])
theorem t51136_ok : checkTreeNode 11 72 9 [1,0,7,3,0,5,8,0,2,4] [] [] t51136 = true := by
  dsimp only [t51136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85439_ok,t85440_ok,t85441_ok,t85442_ok]
  decide +kernel
def t51135 : CertTree := (.branch false t85435 [(1,t85436),(6,t85437),(7,t85438)])
theorem t51135_ok : checkTreeNode 11 72 9 [1,0,7,3,8,5,0,0,2,4] [] [] t51135 = true := by
  dsimp only [t51135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85435_ok,t85436_ok,t85437_ok,t85438_ok]
  decide +kernel
def t51134 : CertTree := (.advance 0 2 t85434)
theorem t51134_ok : checkTreeNode 11 72 9 [1,8,7,3,0,5,0,0,2,4] [] [] t51134 = true := by
  dsimp only [t51134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85434_ok]
  decide +kernel
def t51133 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51133_ok : checkTreeNode 11 72 9 [1,0,7,3,0,5,0,0,2,4] [8] [] t51133 = true := by
  decide +kernel
def t51132 : CertTree := (.branch false t85429 [(2,t85430),(4,t85431),(6,t85432),(7,t85433)])
theorem t51132_ok : checkTreeNode 11 72 9 [1,7,0,3,0,5,0,0,2,4] [] [] t51132 = true := by
  dsimp only [t51132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85429_ok,t85430_ok,t85431_ok,t85432_ok,t85433_ok]
  decide +kernel
def t51131 : CertTree := (.advance 7 9 t85428)
theorem t51131_ok : checkTreeNode 11 72 9 [1,0,0,3,5,0,0,7,2,4] [] [] t51131 = true := by
  dsimp only [t51131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85428_ok]
  decide +kernel
def t51130 : CertTree := (.branch false t85423 [(1,t85424),(2,t85425),(5,t85426),(7,t85427)])
theorem t51130_ok : checkTreeNode 11 72 9 [1,0,0,3,5,0,7,0,2,4] [] [] t51130 = true := by
  dsimp only [t51130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85423_ok,t85424_ok,t85425_ok,t85426_ok,t85427_ok]
  decide +kernel
def t51129 : CertTree := (.branch false t85418 [(1,t85419),(2,t85420),(6,t85421),(7,t85422)])
theorem t51129_ok : checkTreeNode 11 72 9 [1,0,0,3,5,7,0,0,2,4] [] [] t51129 = true := by
  dsimp only [t51129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85418_ok,t85419_ok,t85420_ok,t85421_ok,t85422_ok]
  decide +kernel
def t51128 : CertTree := (.branch false t85413 [(1,t85414),(5,t85415),(6,t85416),(7,t85417)])
theorem t51128_ok : checkTreeNode 11 72 9 [1,0,7,3,5,0,0,0,2,4] [] [] t51128 = true := by
  dsimp only [t51128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85413_ok,t85414_ok,t85415_ok,t85416_ok,t85417_ok]
  decide +kernel
def t26224 : CertTree := (.branch false t51148 [(1,t51149),(2,t51150),(4,t51151),(6,t51152)])
theorem t26224_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,7,2,4] [] [] t26224 = true := by
  dsimp only [t26224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51148_ok,t51149_ok,t51150_ok,t51151_ok,t51152_ok]
  decide +kernel
def t26223 : CertTree := (.branch false t51143 [(1,t51144),(2,t51145),(4,t51146),(7,t51147)])
theorem t26223_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,7,0,2,4] [] [] t26223 = true := by
  dsimp only [t26223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51143_ok,t51144_ok,t51145_ok,t51146_ok,t51147_ok]
  decide +kernel
def t26222 : CertTree := (.branch false t51138 [(1,t51139),(2,t51140),(6,t51141),(7,t51142)])
theorem t26222_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,0,0,2,4] [] [] t26222 = true := by
  dsimp only [t26222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51138_ok,t51139_ok,t51140_ok,t51141_ok,t51142_ok]
  decide +kernel
def t26221 : CertTree := (.branch false t51133 [(1,t51134),(4,t51135),(6,t51136),(7,t51137)])
theorem t26221_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,0,0,2,4] [] [] t26221 = true := by
  dsimp only [t26221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51133_ok,t51134_ok,t51135_ok,t51136_ok,t51137_ok]
  decide +kernel
def t26220 : CertTree := (.advance 0 2 t51132)
theorem t26220_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,0,0,2,4] [] [] t26220 = true := by
  dsimp only [t26220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51132_ok]
  decide +kernel
def t26219 : CertTree := (.dual 10002 [(323,p 0xaaa51cc4472906962882),(107,p 0xaaa49cc3c72906962882),(753,p 0xaaa41cc3c62905922082),(215,p 0x2a39ce34629048a1082)] [])
theorem t26219_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,0,2,4] [7] [] t26219 = true := by
  decide +kernel
def t26218 : CertTree := (.advance 3 5 t51131)
theorem t26218_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,0,7,2,4] [] [] t26218 = true := by
  dsimp only [t26218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51131_ok]
  decide +kernel
def t26217 : CertTree := (.advance 3 5 t51130)
theorem t26217_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,7,0,2,4] [] [] t26217 = true := by
  dsimp only [t26217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51130_ok]
  decide +kernel
def t26216 : CertTree := (.advance 3 5 t51129)
theorem t26216_ok : checkTreeNode 11 72 8 [1,0,0,3,5,7,0,0,2,4] [] [] t26216 = true := by
  dsimp only [t26216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51129_ok]
  decide +kernel
def t26215 : CertTree := (.advance 3 5 t51128)
theorem t26215_ok : checkTreeNode 11 72 8 [1,0,7,3,5,0,0,0,2,4] [] [] t26215 = true := by
  dsimp only [t26215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51128_ok]
  decide +kernel
def t26214 : CertTree := (.conflictDup 0 2 3 5)
theorem t26214_ok : checkTreeNode 11 72 8 [1,7,0,3,5,0,0,0,2,4] [] [] t26214 = true := by
  decide +kernel
def t26213 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t26213_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,0,0,2,4] [7] [] t26213 = true := by
  decide +kernel
def t10726 : CertTree := (.branch false t26219 [(1,t26220),(2,t26221),(4,t26222),(6,t26223),(7,t26224)])
theorem t10726_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,0,0,2,4] [] [] t10726 = true := by
  dsimp only [t10726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26219_ok,t26220_ok,t26221_ok,t26222_ok,t26223_ok,t26224_ok]
  decide +kernel
def t10725 : CertTree := (.branch false t26213 [(1,t26214),(2,t26215),(5,t26216),(6,t26217),(7,t26218)])
theorem t10725_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,0,0,2,4] [] [] t10725 = true := by
  dsimp only [t10725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26213_ok,t26214_ok,t26215_ok,t26216_ok,t26217_ok,t26218_ok]
  decide +kernel
def t3394 : CertTree := (.advance 8 10 t10726)
theorem t3394_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,0,0,2,4] [] [] t3394 = true := by
  dsimp only [t3394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10726_ok]
  decide +kernel
def t3393 : CertTree := (.advance 8 10 t10725)
theorem t3393_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,0,0,2,4] [] [] t3393 = true := by
  dsimp only [t3393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10725_ok]
  decide +kernel
end Pure11L72
