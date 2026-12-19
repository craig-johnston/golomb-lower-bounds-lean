import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230470 : CertTree := (.conflictDup 1 3 7 9)
theorem t230470_ok : checkTreeNode 11 72 19 [1,6,18,5,4,8,3,10,14,2] [] [] t230470 = true := by
  decide +kernel
def t230469 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230469_ok : checkTreeNode 11 72 19 [1,6,0,5,4,8,3,10,14,2] [18] [] t230469 = true := by
  decide +kernel
def t230468 : CertTree := (.conflictDup 0 3 7 10)
theorem t230468_ok : checkTreeNode 11 72 19 [1,5,18,7,4,9,3,14,8,2] [15] [] t230468 = true := by
  decide +kernel
def t230467 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230467_ok : checkTreeNode 11 72 19 [1,5,0,7,4,9,3,14,8,2] [18,15] [] t230467 = true := by
  decide +kernel
def t230115 : CertTree := (.conflictDup 0 5 5 10)
theorem t230115_ok : checkTreeNode 11 72 18 [1,11,14,5,4,17,3,7,6,2] [] [] t230115 = true := by
  decide +kernel
def t230114 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t230114_ok : checkTreeNode 11 72 18 [1,11,14,5,4,0,3,7,6,2] [17] [] t230114 = true := by
  decide +kernel
def t230113 : CertTree := (.branch false t230469 [(2,t230470)])
theorem t230113_ok : checkTreeNode 11 72 18 [1,6,0,5,4,8,3,10,14,2] [] [] t230113 = true := by
  dsimp only [t230113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230469_ok,t230470_ok]
  decide +kernel
def t230112 : CertTree := (.conflictDup 0 4 6 10)
theorem t230112_ok : checkTreeNode 11 72 18 [1,5,13,10,4,8,3,17,7,2] [16] [] t230112 = true := by
  decide +kernel
def t230111 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230111_ok : checkTreeNode 11 72 18 [1,5,13,10,4,8,3,0,7,2] [17,16] [] t230111 = true := by
  decide +kernel
def t230110 : CertTree := (.branch false t230467 [(2,t230468)])
theorem t230110_ok : checkTreeNode 11 72 18 [1,5,0,7,4,9,3,14,8,2] [15] [] t230110 = true := by
  dsimp only [t230110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230467_ok,t230468_ok]
  decide +kernel
def t229282 : CertTree := (.branch false t230114 [(5,t230115)])
theorem t229282_ok : checkTreeNode 11 72 17 [1,11,14,5,4,0,3,7,6,2] [] [] t229282 = true := by
  dsimp only [t229282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230114_ok,t230115_ok]
  decide +kernel
def t229281 : CertTree := (.advance 3 6 t230113)
theorem t229281_ok : checkTreeNode 11 72 17 [1,6,0,5,4,8,3,10,14,2] [] [] t229281 = true := by
  dsimp only [t229281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230113_ok]
  decide +kernel
def t229280 : CertTree := (.conflictDup 3 7 7 10)
theorem t229280_ok : checkTreeNode 11 72 17 [1,5,13,10,4,8,3,16,7,2] [] [] t229280 = true := by
  decide +kernel
def t229279 : CertTree := (.branch false t230111 [(7,t230112)])
theorem t229279_ok : checkTreeNode 11 72 17 [1,5,13,10,4,8,3,0,7,2] [16] [] t229279 = true := by
  dsimp only [t229279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230111_ok,t230112_ok]
  decide +kernel
def t229278 : CertTree := (.conflictDup 0 3 6 10)
theorem t229278_ok : checkTreeNode 11 72 17 [1,5,16,8,4,11,3,10,7,2] [] [] t229278 = true := by
  decide +kernel
def t229277 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229277_ok : checkTreeNode 11 72 17 [1,5,0,8,4,11,3,10,7,2] [16] [] t229277 = true := by
  decide +kernel
def t229276 : CertTree := (.conflictDup 3 7 7 10)
theorem t229276_ok : checkTreeNode 11 72 17 [1,5,15,8,4,10,3,16,7,2] [11] [] t229276 = true := by
  decide +kernel
def t229275 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229275_ok : checkTreeNode 11 72 17 [1,5,15,8,4,10,3,0,7,2] [16,11] [] t229275 = true := by
  decide +kernel
def t229274 : CertTree := (.conflictDup 5 8 8 10)
theorem t229274_ok : checkTreeNode 11 72 17 [1,5,14,9,4,8,3,7,16,2] [] [] t229274 = true := by
  decide +kernel
def t229273 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t229273_ok : checkTreeNode 11 72 17 [1,5,14,9,4,8,3,7,0,2] [16] [] t229273 = true := by
  decide +kernel
def t229272 : CertTree := (.advance 6 8 t230110)
theorem t229272_ok : checkTreeNode 11 72 17 [1,5,0,7,4,9,3,14,8,2] [15] [] t229272 = true := by
  dsimp only [t229272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230110_ok]
  decide +kernel
def t227255 : CertTree := (.advance 6 9 t229282)
theorem t227255_ok : checkTreeNode 11 72 16 [1,11,14,5,4,0,3,7,6,2] [] [] t227255 = true := by
  dsimp only [t227255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229282_ok]
  decide +kernel
def t227254 : CertTree := (.advance 8 10 t229281)
theorem t227254_ok : checkTreeNode 11 72 16 [1,6,0,5,4,8,3,10,14,2] [] [] t227254 = true := by
  dsimp only [t227254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229281_ok]
  decide +kernel
def t227253 : CertTree := (.conflictDup 0 5 7 10)
theorem t227253_ok : checkTreeNode 11 72 16 [1,6,5,9,4,0,3,15,8,2] [] [] t227253 = true := by
  decide +kernel
def t227252 : CertTree := (.conflictDup 2 5 5 7)
theorem t227252_ok : checkTreeNode 11 72 16 [1,6,5,9,4,15,3,0,8,2] [] [] t227252 = true := by
  decide +kernel
def t227251 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t227251_ok : checkTreeNode 11 72 16 [1,6,5,9,4,0,3,0,8,2] [15] [] t227251 = true := by
  decide +kernel
def t227250 : CertTree := (.branch false t229279 [(7,t229280)])
theorem t227250_ok : checkTreeNode 11 72 16 [1,5,13,10,4,8,3,0,7,2] [] [] t227250 = true := by
  dsimp only [t227250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229279_ok,t229280_ok]
  decide +kernel
def t227249 : CertTree := (.branch false t229277 [(2,t229278)])
theorem t227249_ok : checkTreeNode 11 72 16 [1,5,0,8,4,11,3,10,7,2] [] [] t227249 = true := by
  dsimp only [t227249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229277_ok,t229278_ok]
  decide +kernel
def t227248 : CertTree := (.conflictDup 3 6 7 9)
theorem t227248_ok : checkTreeNode 11 72 16 [1,5,0,8,4,10,3,15,7,2] [11] [] t227248 = true := by
  decide +kernel
def t227247 : CertTree := (.branch false t229275 [(7,t229276)])
theorem t227247_ok : checkTreeNode 11 72 16 [1,5,15,8,4,10,3,0,7,2] [11] [] t227247 = true := by
  dsimp only [t227247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229275_ok,t229276_ok]
  decide +kernel
def t227246 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227246_ok : checkTreeNode 11 72 16 [1,5,0,8,4,10,3,0,7,2] [15,11] [] t227246 = true := by
  decide +kernel
def t227245 : CertTree := (.branch false t229273 [(8,t229274)])
theorem t227245_ok : checkTreeNode 11 72 16 [1,5,14,9,4,8,3,7,0,2] [] [] t227245 = true := by
  dsimp only [t227245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229273_ok,t229274_ok]
  decide +kernel
def t227244 : CertTree := (.conflictDup 2 4 7 9)
theorem t227244_ok : checkTreeNode 11 72 16 [1,5,15,7,4,9,3,14,8,2] [] [] t227244 = true := by
  decide +kernel
def t227243 : CertTree := (.advance 4 7 t229272)
theorem t227243_ok : checkTreeNode 11 72 16 [1,5,0,7,4,9,3,14,8,2] [15] [] t227243 = true := by
  dsimp only [t227243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229272_ok]
  decide +kernel
def t227242 : CertTree := (.conflictDup 3 7 7 9)
theorem t227242_ok : checkTreeNode 11 72 16 [1,5,0,7,4,9,3,15,8,2] [14] [] t227242 = true := by
  decide +kernel
def t227241 : CertTree := (.conflictDup 1 3 3 6)
theorem t227241_ok : checkTreeNode 11 72 16 [1,5,15,7,4,9,3,0,8,2] [14] [] t227241 = true := by
  decide +kernel
def t227240 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227240_ok : checkTreeNode 11 72 16 [1,5,0,7,4,9,3,0,8,2] [15,14] [] t227240 = true := by
  decide +kernel
def t223428 : CertTree := (.conflictDup 4 6 6 10)
theorem t223428_ok : checkTreeNode 11 72 15 [1,11,0,5,4,14,3,7,6,2] [] [] t223428 = true := by
  decide +kernel
def t223427 : CertTree := (.advance 7 10 t227255)
theorem t223427_ok : checkTreeNode 11 72 15 [1,11,14,5,4,0,3,7,6,2] [] [] t223427 = true := by
  dsimp only [t223427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227255_ok]
  decide +kernel
def t223426 : CertTree := (.dual 1 [(1,p 0x739818c6)] [])
theorem t223426_ok : checkTreeNode 11 72 15 [1,11,0,5,4,0,3,7,6,2] [14] [] t223426 = true := by
  decide +kernel
def t223425 : CertTree := (.advance 4 7 t227254)
theorem t223425_ok : checkTreeNode 11 72 15 [1,6,0,5,4,8,3,10,14,2] [] [] t223425 = true := by
  dsimp only [t223425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227254_ok]
  decide +kernel
def t223424 : CertTree := (.conflictDup 0 3 5 8)
theorem t223424_ok : checkTreeNode 11 72 15 [1,6,14,5,4,8,3,10,0,2] [] [] t223424 = true := by
  decide +kernel
def t223423 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t223423_ok : checkTreeNode 11 72 15 [1,6,0,5,4,8,3,10,0,2] [14] [] t223423 = true := by
  decide +kernel
def t223422 : CertTree := (.branch false t227251 [(5,t227252),(7,t227253)])
theorem t223422_ok : checkTreeNode 11 72 15 [1,6,5,9,4,0,3,0,8,2] [] [] t223422 = true := by
  dsimp only [t223422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227251_ok,t227252_ok,t227253_ok]
  decide +kernel
def t223421 : CertTree := (.advance 4 7 t227250)
theorem t223421_ok : checkTreeNode 11 72 15 [1,5,13,10,4,8,3,0,7,2] [] [] t223421 = true := by
  dsimp only [t223421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227250_ok]
  decide +kernel
def t223420 : CertTree := (.advance 4 6 t227249)
theorem t223420_ok : checkTreeNode 11 72 15 [1,5,0,8,4,11,3,10,7,2] [] [] t223420 = true := by
  dsimp only [t223420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227249_ok]
  decide +kernel
def t223419 : CertTree := (.conflictDup 5 7 7 9)
theorem t223419_ok : checkTreeNode 11 72 15 [1,5,0,8,4,14,3,10,7,2] [11] [] t223419 = true := by
  decide +kernel
def t223418 : CertTree := (.conflictDup 1 3 7 10)
theorem t223418_ok : checkTreeNode 11 72 15 [1,5,14,8,4,0,3,10,7,2] [11] [] t223418 = true := by
  decide +kernel
def t223417 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t223417_ok : checkTreeNode 11 72 15 [1,5,0,8,4,0,3,10,7,2] [14,11] [] t223417 = true := by
  decide +kernel
def t223416 : CertTree := (.branch false t227246 [(2,t227247),(7,t227248)])
theorem t223416_ok : checkTreeNode 11 72 15 [1,5,0,8,4,10,3,0,7,2] [11] [] t223416 = true := by
  dsimp only [t223416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227246_ok,t227247_ok,t227248_ok]
  decide +kernel
def t223415 : CertTree := (.conflictDup 3 6 7 9)
theorem t223415_ok : checkTreeNode 11 72 15 [1,5,0,9,4,8,3,7,14,2] [] [] t223415 = true := by
  decide +kernel
def t223414 : CertTree := (.advance 4 7 t227245)
theorem t223414_ok : checkTreeNode 11 72 15 [1,5,14,9,4,8,3,7,0,2] [] [] t223414 = true := by
  dsimp only [t223414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227245_ok]
  decide +kernel
def t223413 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t223413_ok : checkTreeNode 11 72 15 [1,5,0,9,4,8,3,7,0,2] [14] [] t223413 = true := by
  decide +kernel
def t223412 : CertTree := (.conflictDup 4 6 7 10)
theorem t223412_ok : checkTreeNode 11 72 15 [1,5,0,8,4,14,3,7,9,2] [13] [] t223412 = true := by
  decide +kernel
def t223411 : CertTree := (.conflictDup 1 3 6 9)
theorem t223411_ok : checkTreeNode 11 72 15 [1,5,14,8,4,0,3,7,9,2] [13] [] t223411 = true := by
  decide +kernel
def t223410 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t223410_ok : checkTreeNode 11 72 15 [1,5,0,8,4,0,3,7,9,2] [14,13] [] t223410 = true := by
  decide +kernel
def t223409 : CertTree := (.conflictDup 5 7 7 9)
theorem t223409_ok : checkTreeNode 11 72 15 [1,5,0,7,4,14,3,9,8,2] [13] [] t223409 = true := by
  decide +kernel
def t223408 : CertTree := (.conflictDup 1 3 7 10)
theorem t223408_ok : checkTreeNode 11 72 15 [1,5,14,7,4,0,3,9,8,2] [13] [] t223408 = true := by
  decide +kernel
def t223407 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t223407_ok : checkTreeNode 11 72 15 [1,5,0,7,4,0,3,9,8,2] [14,13] [] t223407 = true := by
  decide +kernel
def t223406 : CertTree := (.branch false t227243 [(2,t227244)])
theorem t223406_ok : checkTreeNode 11 72 15 [1,5,0,7,4,9,3,14,8,2] [] [] t223406 = true := by
  dsimp only [t223406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227243_ok,t227244_ok]
  decide +kernel
def t223405 : CertTree := (.conflictDup 0 3 3 6)
theorem t223405_ok : checkTreeNode 11 72 15 [1,5,14,7,4,9,3,0,8,2] [] [] t223405 = true := by
  decide +kernel
def t223404 : CertTree := (.branch false t227240 [(2,t227241),(7,t227242)])
theorem t223404_ok : checkTreeNode 11 72 15 [1,5,0,7,4,9,3,0,8,2] [14] [] t223404 = true := by
  dsimp only [t223404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227240_ok,t227241_ok,t227242_ok]
  decide +kernel
def t214406 : CertTree := (.branch false t223426 [(2,t223427),(5,t223428)])
theorem t214406_ok : checkTreeNode 11 72 14 [1,11,0,5,4,0,3,7,6,2] [] [] t214406 = true := by
  dsimp only [t214406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223426_ok,t223427_ok,t223428_ok]
  decide +kernel
def t214405 : CertTree := (.conflictDup 1 4 6 9)
theorem t214405_ok : checkTreeNode 11 72 14 [1,10,7,5,4,0,3,13,6,2] [] [] t214405 = true := by
  decide +kernel
def t214404 : CertTree := (.conflictDup 2 5 5 7)
theorem t214404_ok : checkTreeNode 11 72 14 [1,10,7,5,4,13,3,0,6,2] [] [] t214404 = true := by
  decide +kernel
def t214403 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t214403_ok : checkTreeNode 11 72 14 [1,10,7,5,4,0,3,0,6,2] [13] [] t214403 = true := by
  decide +kernel
def t214402 : CertTree := (.conflictDup 4 7 7 10)
theorem t214402_ok : checkTreeNode 11 72 14 [1,6,0,5,4,13,3,8,10,2] [] [] t214402 = true := by
  decide +kernel
def t214401 : CertTree := (.conflictDup 0 3 7 10)
theorem t214401_ok : checkTreeNode 11 72 14 [1,6,13,5,4,0,3,8,10,2] [] [] t214401 = true := by
  decide +kernel
def t214400 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t214400_ok : checkTreeNode 11 72 14 [1,6,0,5,4,0,3,8,10,2] [13] [] t214400 = true := by
  decide +kernel
def t214399 : CertTree := (.branch false t223423 [(2,t223424),(8,t223425)])
theorem t214399_ok : checkTreeNode 11 72 14 [1,6,0,5,4,8,3,10,0,2] [] [] t214399 = true := by
  dsimp only [t214399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223423_ok,t223424_ok,t223425_ok]
  decide +kernel
def t214398 : CertTree := (.conflictDup 1 4 7 10)
theorem t214398_ok : checkTreeNode 11 72 14 [1,9,5,7,4,0,3,13,6,2] [] [] t214398 = true := by
  decide +kernel
def t214397 : CertTree := (.conflictDup 2 5 5 7)
theorem t214397_ok : checkTreeNode 11 72 14 [1,9,5,7,4,13,3,0,6,2] [] [] t214397 = true := by
  decide +kernel
def t214396 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t214396_ok : checkTreeNode 11 72 14 [1,9,5,7,4,0,3,0,6,2] [13] [] t214396 = true := by
  decide +kernel
def t214395 : CertTree := (.advance 2 4 t223422)
theorem t214395_ok : checkTreeNode 11 72 14 [1,6,5,9,4,0,3,0,8,2] [] [] t214395 = true := by
  dsimp only [t214395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223422_ok]
  decide +kernel
def t214394 : CertTree := (.conflictDup 3 6 7 10)
theorem t214394_ok : checkTreeNode 11 72 14 [1,5,0,10,4,8,3,13,7,2] [] [] t214394 = true := by
  decide +kernel
def t214393 : CertTree := (.advance 3 5 t223421)
theorem t214393_ok : checkTreeNode 11 72 14 [1,5,13,10,4,8,3,0,7,2] [] [] t214393 = true := by
  dsimp only [t214393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223421_ok]
  decide +kernel
def t214392 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t214392_ok : checkTreeNode 11 72 14 [1,5,0,10,4,8,3,0,7,2] [13] [] t214392 = true := by
  decide +kernel
def t214391 : CertTree := (.advance 5 7 t223420)
theorem t214391_ok : checkTreeNode 11 72 14 [1,5,0,8,4,11,3,10,7,2] [] [] t214391 = true := by
  dsimp only [t214391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223420_ok]
  decide +kernel
def t214390 : CertTree := (.branch false t223417 [(2,t223418),(5,t223419)])
theorem t214390_ok : checkTreeNode 11 72 14 [1,5,0,8,4,0,3,10,7,2] [11] [] t214390 = true := by
  dsimp only [t214390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223417_ok,t223418_ok,t223419_ok]
  decide +kernel
def t214389 : CertTree := (.advance 4 6 t223416)
theorem t214389_ok : checkTreeNode 11 72 14 [1,5,0,8,4,10,3,0,7,2] [11] [] t214389 = true := by
  dsimp only [t214389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223416_ok]
  decide +kernel
def t214388 : CertTree := (.conflictDup 4 7 7 10)
theorem t214388_ok : checkTreeNode 11 72 14 [1,5,0,8,4,13,3,11,7,2] [10] [] t214388 = true := by
  decide +kernel
def t214387 : CertTree := (.conflictDup 1 3 7 9)
theorem t214387_ok : checkTreeNode 11 72 14 [1,5,13,8,4,0,3,11,7,2] [10] [] t214387 = true := by
  decide +kernel
def t214386 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214386_ok : checkTreeNode 11 72 14 [1,5,0,8,4,0,3,11,7,2] [13,10] [] t214386 = true := by
  decide +kernel
def t214385 : CertTree := (.conflictDup 3 6 6 9)
theorem t214385_ok : checkTreeNode 11 72 14 [1,5,0,8,4,11,3,13,7,2] [10] [] t214385 = true := by
  decide +kernel
def t214384 : CertTree := (.conflictDup 1 3 4 7)
theorem t214384_ok : checkTreeNode 11 72 14 [1,5,13,8,4,11,3,0,7,2] [10] [] t214384 = true := by
  decide +kernel
def t214383 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214383_ok : checkTreeNode 11 72 14 [1,5,0,8,4,11,3,0,7,2] [13,10] [] t214383 = true := by
  decide +kernel
def t214382 : CertTree := (.branch false t223413 [(2,t223414),(8,t223415)])
theorem t214382_ok : checkTreeNode 11 72 14 [1,5,0,9,4,8,3,7,0,2] [] [] t214382 = true := by
  dsimp only [t214382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223413_ok,t223414_ok,t223415_ok]
  decide +kernel
def t214381 : CertTree := (.conflictDup 5 7 7 9)
theorem t214381_ok : checkTreeNode 11 72 14 [1,5,0,8,4,13,3,7,9,2] [] [] t214381 = true := by
  decide +kernel
def t214380 : CertTree := (.conflictDup 1 3 7 10)
theorem t214380_ok : checkTreeNode 11 72 14 [1,5,13,8,4,0,3,7,9,2] [] [] t214380 = true := by
  decide +kernel
def t214379 : CertTree := (.branch false t223410 [(2,t223411),(5,t223412)])
theorem t214379_ok : checkTreeNode 11 72 14 [1,5,0,8,4,0,3,7,9,2] [13] [] t214379 = true := by
  dsimp only [t214379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223410_ok,t223411_ok,t223412_ok]
  decide +kernel
def t214378 : CertTree := (.conflictDup 4 6 7 9)
theorem t214378_ok : checkTreeNode 11 72 14 [1,5,0,7,4,13,3,9,8,2] [] [] t214378 = true := by
  decide +kernel
def t214377 : CertTree := (.conflictDup 0 3 7 10)
theorem t214377_ok : checkTreeNode 11 72 14 [1,5,13,7,4,0,3,9,8,2] [] [] t214377 = true := by
  decide +kernel
def t214376 : CertTree := (.branch false t223407 [(2,t223408),(5,t223409)])
theorem t214376_ok : checkTreeNode 11 72 14 [1,5,0,7,4,0,3,9,8,2] [13] [] t214376 = true := by
  dsimp only [t214376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223407_ok,t223408_ok,t223409_ok]
  decide +kernel
def t214375 : CertTree := (.branch false t223404 [(2,t223405),(7,t223406)])
theorem t214375_ok : checkTreeNode 11 72 14 [1,5,0,7,4,9,3,0,8,2] [] [] t214375 = true := by
  dsimp only [t214375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223404_ok,t223405_ok,t223406_ok]
  decide +kernel
def t196137 : CertTree := (.advance 7 9 t214406)
theorem t196137_ok : checkTreeNode 11 72 13 [1,11,0,5,4,0,3,7,6,2] [] [] t196137 = true := by
  dsimp only [t196137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214406_ok]
  decide +kernel
def t196136 : CertTree := (.dual 30 [(1,p 0x6962882),(2,p 0x5922082),(2,p 0x38e1882),(1,p 0xa1082)] [])
theorem t196136_ok : checkTreeNode 11 72 13 [1,0,0,5,4,7,3,12,6,2] [] [] t196136 = true := by
  decide +kernel
def t196135 : CertTree := (.dual 10005 [(556,p 0xa94838a418520a2104162882),(2777,p 0x21080a1082)] [])
theorem t196135_ok : checkTreeNode 11 72 13 [1,0,12,5,4,7,3,0,6,2] [] [] t196135 = true := by
  decide +kernel
def t196134 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t196134_ok : checkTreeNode 11 72 13 [1,12,0,5,4,7,3,0,6,2] [] [] t196134 = true := by
  decide +kernel
def t196133 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t196133_ok : checkTreeNode 11 72 13 [1,0,0,5,4,7,3,0,6,2] [12] [] t196133 = true := by
  decide +kernel
def t196132 : CertTree := (.branch false t214403 [(5,t214404),(7,t214405)])
theorem t196132_ok : checkTreeNode 11 72 13 [1,10,7,5,4,0,3,0,6,2] [] [] t196132 = true := by
  dsimp only [t196132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214403_ok,t214404_ok,t214405_ok]
  decide +kernel
def t196131 : CertTree := (.conflictDup 3 6 7 10)
theorem t196131_ok : checkTreeNode 11 72 13 [1,6,0,5,4,12,3,11,8,2] [] [] t196131 = true := by
  decide +kernel
def t196130 : CertTree := (.conflictDup 2 5 7 10)
theorem t196130_ok : checkTreeNode 11 72 13 [1,6,12,5,4,0,3,11,8,2] [] [] t196130 = true := by
  decide +kernel
def t196129 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t196129_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,3,11,8,2] [12] [] t196129 = true := by
  decide +kernel
def t196128 : CertTree := (.conflictDup 3 6 7 9)
theorem t196128_ok : checkTreeNode 11 72 13 [1,6,0,5,4,11,3,12,8,2] [] [] t196128 = true := by
  decide +kernel
def t196127 : CertTree := (.conflictDup 1 3 4 7)
theorem t196127_ok : checkTreeNode 11 72 13 [1,6,12,5,4,11,3,0,8,2] [] [] t196127 = true := by
  decide +kernel
def t196126 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t196126_ok : checkTreeNode 11 72 13 [1,6,0,5,4,11,3,0,8,2] [12] [] t196126 = true := by
  decide +kernel
def t196125 : CertTree := (.conflictDup 1 4 7 10)
theorem t196125_ok : checkTreeNode 11 72 13 [1,6,11,5,4,0,3,12,8,2] [] [] t196125 = true := by
  decide +kernel
def t196124 : CertTree := (.conflictDup 2 4 4 6)
theorem t196124_ok : checkTreeNode 11 72 13 [1,6,11,5,4,12,3,0,8,2] [] [] t196124 = true := by
  decide +kernel
def t196123 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t196123_ok : checkTreeNode 11 72 13 [1,6,11,5,4,0,3,0,8,2] [12] [] t196123 = true := by
  decide +kernel
def t196122 : CertTree := (.branch false t214400 [(2,t214401),(5,t214402)])
theorem t196122_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,3,8,10,2] [] [] t196122 = true := by
  dsimp only [t196122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214400_ok,t214401_ok,t214402_ok]
  decide +kernel
def t196121 : CertTree := (.conflictDup 4 6 8 10)
theorem t196121_ok : checkTreeNode 11 72 13 [1,6,0,5,4,10,3,8,12,2] [] [] t196121 = true := by
  decide +kernel
def t196120 : CertTree := (.conflictDup 2 5 5 8)
theorem t196120_ok : checkTreeNode 11 72 13 [1,6,12,5,4,10,3,8,0,2] [] [] t196120 = true := by
  decide +kernel
def t196119 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196119_ok : checkTreeNode 11 72 13 [1,6,0,5,4,10,3,8,0,2] [12] [] t196119 = true := by
  decide +kernel
def t196118 : CertTree := (.conflictDup 0 4 7 10)
theorem t196118_ok : checkTreeNode 11 72 13 [1,6,10,5,4,0,3,8,12,2] [] [] t196118 = true := by
  decide +kernel
def t196117 : CertTree := (.conflictDup 2 4 5 7)
theorem t196117_ok : checkTreeNode 11 72 13 [1,6,10,5,4,12,3,8,0,2] [] [] t196117 = true := by
  decide +kernel
def t196116 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196116_ok : checkTreeNode 11 72 13 [1,6,10,5,4,0,3,8,0,2] [12] [] t196116 = true := by
  decide +kernel
def t196115 : CertTree := (.advance 6 8 t214399)
theorem t196115_ok : checkTreeNode 11 72 13 [1,6,0,5,4,8,3,10,0,2] [] [] t196115 = true := by
  dsimp only [t196115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214399_ok]
  decide +kernel
def t196114 : CertTree := (.branch false t214396 [(5,t214397),(7,t214398)])
theorem t196114_ok : checkTreeNode 11 72 13 [1,9,5,7,4,0,3,0,6,2] [] [] t196114 = true := by
  dsimp only [t196114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214396_ok,t214397_ok,t214398_ok]
  decide +kernel
def t196113 : CertTree := (.advance 3 5 t214395)
theorem t196113_ok : checkTreeNode 11 72 13 [1,6,5,9,4,0,3,0,8,2] [] [] t196113 = true := by
  dsimp only [t196113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214395_ok]
  decide +kernel
def t196112 : CertTree := (.conflictDup 5 7 7 9)
theorem t196112_ok : checkTreeNode 11 72 13 [1,5,0,10,4,12,3,8,7,2] [] [] t196112 = true := by
  decide +kernel
def t196111 : CertTree := (.conflictDup 1 3 7 10)
theorem t196111_ok : checkTreeNode 11 72 13 [1,5,12,10,4,0,3,8,7,2] [] [] t196111 = true := by
  decide +kernel
def t196110 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t196110_ok : checkTreeNode 11 72 13 [1,5,0,10,4,0,3,8,7,2] [12] [] t196110 = true := by
  decide +kernel
def t196109 : CertTree := (.branch false t214392 [(2,t214393),(7,t214394)])
theorem t196109_ok : checkTreeNode 11 72 13 [1,5,0,10,4,8,3,0,7,2] [] [] t196109 = true := by
  dsimp only [t196109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214392_ok,t214393_ok,t214394_ok]
  decide +kernel
def t196108 : CertTree := (.advance 6 8 t214391)
theorem t196108_ok : checkTreeNode 11 72 13 [1,5,0,8,4,11,3,10,7,2] [] [] t196108 = true := by
  dsimp only [t196108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214391_ok]
  decide +kernel
def t196107 : CertTree := (.advance 6 8 t214390)
theorem t196107_ok : checkTreeNode 11 72 13 [1,5,0,8,4,0,3,10,7,2] [11] [] t196107 = true := by
  dsimp only [t196107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214390_ok]
  decide +kernel
def t196106 : CertTree := (.advance 5 7 t214389)
theorem t196106_ok : checkTreeNode 11 72 13 [1,5,0,8,4,10,3,0,7,2] [11] [] t196106 = true := by
  dsimp only [t196106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214389_ok]
  decide +kernel
def t196105 : CertTree := (.branch false t214386 [(2,t214387),(5,t214388)])
theorem t196105_ok : checkTreeNode 11 72 13 [1,5,0,8,4,0,3,11,7,2] [10] [] t196105 = true := by
  dsimp only [t196105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214386_ok,t214387_ok,t214388_ok]
  decide +kernel
def t196104 : CertTree := (.branch false t214383 [(2,t214384),(7,t214385)])
theorem t196104_ok : checkTreeNode 11 72 13 [1,5,0,8,4,11,3,0,7,2] [10] [] t196104 = true := by
  dsimp only [t196104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214383_ok,t214384_ok,t214385_ok]
  decide +kernel
def t196103 : CertTree := (.advance 3 5 t214382)
theorem t196103_ok : checkTreeNode 11 72 13 [1,5,0,9,4,8,3,7,0,2] [] [] t196103 = true := by
  dsimp only [t196103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214382_ok]
  decide +kernel
def t196102 : CertTree := (.branch false t214379 [(2,t214380),(5,t214381)])
theorem t196102_ok : checkTreeNode 11 72 13 [1,5,0,8,4,0,3,7,9,2] [] [] t196102 = true := by
  dsimp only [t196102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214379_ok,t214380_ok,t214381_ok]
  decide +kernel
def t196101 : CertTree := (.conflictDup 4 6 7 9)
theorem t196101_ok : checkTreeNode 11 72 13 [1,5,8,0,4,12,3,7,9,2] [] [] t196101 = true := by
  decide +kernel
def t196100 : CertTree := (.conflictDup 3 5 7 9)
theorem t196100_ok : checkTreeNode 11 72 13 [1,5,8,12,4,0,3,7,9,2] [] [] t196100 = true := by
  decide +kernel
def t196099 : CertTree := (.dual 9997 [(247,p 0x4c831468a41852082902),(185,p 0x4c831458a41852082902),(617,p 0x4c831458a41842082102),(247,p 0x44831458a41842082102),(185,p 0x44731458a41842082102)] [])
theorem t196099_ok : checkTreeNode 11 72 13 [1,5,8,0,4,0,3,7,9,2] [12] [] t196099 = true := by
  decide +kernel
def t196098 : CertTree := (.branch false t214376 [(2,t214377),(5,t214378)])
theorem t196098_ok : checkTreeNode 11 72 13 [1,5,0,7,4,0,3,9,8,2] [] [] t196098 = true := by
  dsimp only [t196098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214376_ok,t214377_ok,t214378_ok]
  decide +kernel
def t196097 : CertTree := (.advance 4 6 t214375)
theorem t196097_ok : checkTreeNode 11 72 13 [1,5,0,7,4,9,3,0,8,2] [] [] t196097 = true := by
  dsimp only [t196097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214375_ok]
  decide +kernel
def t196096 : CertTree := (.conflictDup 0 4 7 10)
theorem t196096_ok : checkTreeNode 11 72 13 [1,5,9,7,4,0,3,12,8,2] [] [] t196096 = true := by
  decide +kernel
def t196095 : CertTree := (.conflictDup 0 3 5 7)
theorem t196095_ok : checkTreeNode 11 72 13 [1,5,9,7,4,12,3,0,8,2] [] [] t196095 = true := by
  decide +kernel
def t196094 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t196094_ok : checkTreeNode 11 72 13 [1,5,9,7,4,0,3,0,8,2] [12] [] t196094 = true := by
  decide +kernel
def t167472 : CertTree := (.conflictDup 4 6 7 10)
theorem t167472_ok : checkTreeNode 11 72 12 [1,0,0,5,4,11,3,7,6,2] [] [] t167472 = true := by
  decide +kernel
def t167471 : CertTree := (.conflictDup 2 4 6 9)
theorem t167471_ok : checkTreeNode 11 72 12 [1,0,11,5,4,0,3,7,6,2] [] [] t167471 = true := by
  decide +kernel
def t167470 : CertTree := (.advance 0 2 t196137)
theorem t167470_ok : checkTreeNode 11 72 12 [1,11,0,5,4,0,3,7,6,2] [] [] t167470 = true := by
  dsimp only [t167470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196137_ok]
  decide +kernel
def t167469 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t167469_ok : checkTreeNode 11 72 12 [1,0,0,5,4,0,3,7,6,2] [11] [] t167469 = true := by
  decide +kernel
def t167468 : CertTree := (.branch false t196133 [(1,t196134),(2,t196135),(7,t196136)])
theorem t167468_ok : checkTreeNode 11 72 12 [1,0,0,5,4,7,3,0,6,2] [] [] t167468 = true := by
  dsimp only [t167468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196133_ok,t196134_ok,t196135_ok,t196136_ok]
  decide +kernel
def t167467 : CertTree := (.advance 2 4 t196132)
theorem t167467_ok : checkTreeNode 11 72 12 [1,10,7,5,4,0,3,0,6,2] [] [] t167467 = true := by
  dsimp only [t167467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196132_ok]
  decide +kernel
def t167466 : CertTree := (.branch false t196129 [(2,t196130),(5,t196131)])
theorem t167466_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,3,11,8,2] [] [] t167466 = true := by
  dsimp only [t167466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196129_ok,t196130_ok,t196131_ok]
  decide +kernel
def t167465 : CertTree := (.branch false t196126 [(2,t196127),(7,t196128)])
theorem t167465_ok : checkTreeNode 11 72 12 [1,6,0,5,4,11,3,0,8,2] [] [] t167465 = true := by
  dsimp only [t167465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196126_ok,t196127_ok,t196128_ok]
  decide +kernel
def t167464 : CertTree := (.branch false t196123 [(5,t196124),(7,t196125)])
theorem t167464_ok : checkTreeNode 11 72 12 [1,6,11,5,4,0,3,0,8,2] [] [] t167464 = true := by
  dsimp only [t167464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196123_ok,t196124_ok,t196125_ok]
  decide +kernel
def t167463 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t167463_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,3,0,8,2] [11] [] t167463 = true := by
  decide +kernel
def t167462 : CertTree := (.advance 8 10 t196122)
theorem t167462_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,3,8,10,2] [] [] t167462 = true := by
  dsimp only [t167462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196122_ok]
  decide +kernel
def t167461 : CertTree := (.branch false t196119 [(2,t196120),(8,t196121)])
theorem t167461_ok : checkTreeNode 11 72 12 [1,6,0,5,4,10,3,8,0,2] [] [] t167461 = true := by
  dsimp only [t167461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196119_ok,t196120_ok,t196121_ok]
  decide +kernel
def t167460 : CertTree := (.branch false t196116 [(5,t196117),(8,t196118)])
theorem t167460_ok : checkTreeNode 11 72 12 [1,6,10,5,4,0,3,8,0,2] [] [] t167460 = true := by
  dsimp only [t167460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196116_ok,t196117_ok,t196118_ok]
  decide +kernel
def t167459 : CertTree := (.advance 4 6 t196115)
theorem t167459_ok : checkTreeNode 11 72 12 [1,6,0,5,4,8,3,10,0,2] [] [] t167459 = true := by
  dsimp only [t167459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196115_ok]
  decide +kernel
def t167458 : CertTree := (.advance 2 4 t196114)
theorem t167458_ok : checkTreeNode 11 72 12 [1,9,5,7,4,0,3,0,6,2] [] [] t167458 = true := by
  dsimp only [t167458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196114_ok]
  decide +kernel
def t167457 : CertTree := (.conflictDup 0 3 8 10)
theorem t167457_ok : checkTreeNode 11 72 12 [1,7,5,10,4,0,3,6,11,2] [] [] t167457 = true := by
  decide +kernel
def t167456 : CertTree := (.conflictDup 3 5 5 7)
theorem t167456_ok : checkTreeNode 11 72 12 [1,7,5,10,4,11,3,6,0,2] [] [] t167456 = true := by
  decide +kernel
def t167455 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167455_ok : checkTreeNode 11 72 12 [1,7,5,10,4,0,3,6,0,2] [11] [] t167455 = true := by
  decide +kernel
def t167454 : CertTree := (.advance 0 3 t196113)
theorem t167454_ok : checkTreeNode 11 72 12 [1,6,5,9,4,0,3,0,8,2] [] [] t167454 = true := by
  dsimp only [t167454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196113_ok]
  decide +kernel
def t167453 : CertTree := (.branch false t196110 [(2,t196111),(5,t196112)])
theorem t167453_ok : checkTreeNode 11 72 12 [1,5,0,10,4,0,3,8,7,2] [] [] t167453 = true := by
  dsimp only [t167453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196110_ok,t196111_ok,t196112_ok]
  decide +kernel
def t167452 : CertTree := (.advance 4 6 t196109)
theorem t167452_ok : checkTreeNode 11 72 12 [1,5,0,10,4,8,3,0,7,2] [] [] t167452 = true := by
  dsimp only [t167452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196109_ok]
  decide +kernel
def t167451 : CertTree := (.advance 3 5 t196108)
theorem t167451_ok : checkTreeNode 11 72 12 [1,5,0,8,4,11,3,10,7,2] [] [] t167451 = true := by
  dsimp only [t167451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196108_ok]
  decide +kernel
def t167450 : CertTree := (.conflictDup 2 4 7 10)
theorem t167450_ok : checkTreeNode 11 72 12 [1,5,11,8,4,0,3,10,7,2] [] [] t167450 = true := by
  decide +kernel
def t167449 : CertTree := (.advance 3 5 t196107)
theorem t167449_ok : checkTreeNode 11 72 12 [1,5,0,8,4,0,3,10,7,2] [11] [] t167449 = true := by
  dsimp only [t167449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196107_ok]
  decide +kernel
def t167448 : CertTree := (.conflictDup 4 6 6 8)
theorem t167448_ok : checkTreeNode 11 72 12 [1,5,0,8,4,10,3,11,7,2] [] [] t167448 = true := by
  decide +kernel
def t167447 : CertTree := (.conflictDup 0 3 4 7)
theorem t167447_ok : checkTreeNode 11 72 12 [1,5,11,8,4,10,3,0,7,2] [] [] t167447 = true := by
  decide +kernel
def t167446 : CertTree := (.advance 3 5 t196106)
theorem t167446_ok : checkTreeNode 11 72 12 [1,5,0,8,4,10,3,0,7,2] [11] [] t167446 = true := by
  dsimp only [t167446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196106_ok]
  decide +kernel
def t167445 : CertTree := (.conflictDup 2 4 7 9)
theorem t167445_ok : checkTreeNode 11 72 12 [1,5,10,8,4,0,3,11,7,2] [] [] t167445 = true := by
  decide +kernel
def t167444 : CertTree := (.conflictDup 2 4 4 7)
theorem t167444_ok : checkTreeNode 11 72 12 [1,5,10,8,4,11,3,0,7,2] [] [] t167444 = true := by
  decide +kernel
def t167443 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167443_ok : checkTreeNode 11 72 12 [1,5,10,8,4,0,3,0,7,2] [11] [] t167443 = true := by
  decide +kernel
def t167442 : CertTree := (.advance 3 5 t196105)
theorem t167442_ok : checkTreeNode 11 72 12 [1,5,0,8,4,0,3,11,7,2] [10] [] t167442 = true := by
  dsimp only [t167442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196105_ok]
  decide +kernel
def t167441 : CertTree := (.advance 3 5 t196104)
theorem t167441_ok : checkTreeNode 11 72 12 [1,5,0,8,4,11,3,0,7,2] [10] [] t167441 = true := by
  dsimp only [t167441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196104_ok]
  decide +kernel
def t167440 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167440_ok : checkTreeNode 11 72 12 [1,5,11,8,4,0,3,0,7,2] [10] [] t167440 = true := by
  decide +kernel
def t167439 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167439_ok : checkTreeNode 11 72 12 [1,5,0,8,4,0,3,0,7,2] [11,10] [] t167439 = true := by
  decide +kernel
def t167438 : CertTree := (.conflictDup 0 3 6 8)
theorem t167438_ok : checkTreeNode 11 72 12 [1,5,8,0,4,0,3,11,7,2] [10] [] t167438 = true := by
  decide +kernel
def t167437 : CertTree := (.conflictDup 0 3 5 7)
theorem t167437_ok : checkTreeNode 11 72 12 [1,5,8,0,4,11,3,0,7,2] [10] [] t167437 = true := by
  decide +kernel
def t167436 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167436_ok : checkTreeNode 11 72 12 [1,5,8,11,4,0,3,0,7,2] [10] [] t167436 = true := by
  decide +kernel
def t167435 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167435_ok : checkTreeNode 11 72 12 [1,5,8,0,4,0,3,0,7,2] [11,10] [] t167435 = true := by
  decide +kernel
def t167434 : CertTree := (.conflictDup 3 5 6 8)
theorem t167434_ok : checkTreeNode 11 72 12 [1,5,0,10,4,0,3,11,7,2] [8] [] t167434 = true := by
  decide +kernel
def t167433 : CertTree := (.conflictDup 3 5 5 7)
theorem t167433_ok : checkTreeNode 11 72 12 [1,5,0,10,4,11,3,0,7,2] [8] [] t167433 = true := by
  decide +kernel
def t167432 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167432_ok : checkTreeNode 11 72 12 [1,5,11,10,4,0,3,0,7,2] [8] [] t167432 = true := by
  decide +kernel
def t167431 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t167431_ok : checkTreeNode 11 72 12 [1,5,0,10,4,0,3,0,7,2] [11,8] [] t167431 = true := by
  decide +kernel
def t167430 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t167430_ok : checkTreeNode 11 72 12 [1,5,10,0,4,0,3,11,7,2] [8] [] t167430 = true := by
  decide +kernel
def t167429 : CertTree := (.conflictDup 1 3 4 6)
theorem t167429_ok : checkTreeNode 11 72 12 [1,5,10,0,4,11,3,0,7,2] [8] [] t167429 = true := by
  decide +kernel
def t167428 : CertTree := (.conflictDup 1 3 3 5)
theorem t167428_ok : checkTreeNode 11 72 12 [1,5,10,11,4,0,3,0,7,2] [8] [] t167428 = true := by
  decide +kernel
def t167427 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167427_ok : checkTreeNode 11 72 12 [1,5,10,0,4,0,3,0,7,2] [11,8] [] t167427 = true := by
  decide +kernel
def t167426 : CertTree := (.advance 4 6 t196103)
theorem t167426_ok : checkTreeNode 11 72 12 [1,5,0,9,4,8,3,7,0,2] [] [] t167426 = true := by
  dsimp only [t167426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196103_ok]
  decide +kernel
def t167425 : CertTree := (.advance 3 5 t196102)
theorem t167425_ok : checkTreeNode 11 72 12 [1,5,0,8,4,0,3,7,9,2] [] [] t167425 = true := by
  dsimp only [t167425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196102_ok]
  decide +kernel
def t167424 : CertTree := (.conflictDup 0 4 6 10)
theorem t167424_ok : checkTreeNode 11 72 12 [1,5,9,8,4,0,3,7,11,2] [] [] t167424 = true := by
  decide +kernel
def t167423 : CertTree := (.conflictDup 2 5 5 8)
theorem t167423_ok : checkTreeNode 11 72 12 [1,5,9,8,4,11,3,7,0,2] [] [] t167423 = true := by
  decide +kernel
def t167422 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167422_ok : checkTreeNode 11 72 12 [1,5,9,8,4,0,3,7,0,2] [11] [] t167422 = true := by
  decide +kernel
def t167421 : CertTree := (.branch false t196099 [(3,t196100),(5,t196101)])
theorem t167421_ok : checkTreeNode 11 72 12 [1,5,8,0,4,0,3,7,9,2] [] [] t167421 = true := by
  dsimp only [t167421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196099_ok,t196100_ok,t196101_ok]
  decide +kernel
def t167420 : CertTree := (.advance 6 8 t196098)
theorem t167420_ok : checkTreeNode 11 72 12 [1,5,0,7,4,0,3,9,8,2] [] [] t167420 = true := by
  dsimp only [t167420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196098_ok]
  decide +kernel
def t167419 : CertTree := (.advance 5 7 t196097)
theorem t167419_ok : checkTreeNode 11 72 12 [1,5,0,7,4,9,3,0,8,2] [] [] t167419 = true := by
  dsimp only [t167419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196097_ok]
  decide +kernel
def t167418 : CertTree := (.branch false t196094 [(5,t196095),(7,t196096)])
theorem t167418_ok : checkTreeNode 11 72 12 [1,5,9,7,4,0,3,0,8,2] [] [] t167418 = true := by
  dsimp only [t167418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196094_ok,t196095_ok,t196096_ok]
  decide +kernel
def t130881 : CertTree := (.branch false t167469 [(1,t167470),(2,t167471),(5,t167472)])
theorem t130881_ok : checkTreeNode 11 72 11 [1,0,0,5,4,0,3,7,6,2] [] [] t130881 = true := by
  dsimp only [t130881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167469_ok,t167470_ok,t167471_ok,t167472_ok]
  decide +kernel
def t130880 : CertTree := (.advance 4 6 t167468)
theorem t130880_ok : checkTreeNode 11 72 11 [1,0,0,5,4,7,3,0,6,2] [] [] t130880 = true := by
  dsimp only [t130880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167468_ok]
  decide +kernel
def t130879 : CertTree := (.conflictDup 2 5 7 9)
theorem t130879_ok : checkTreeNode 11 72 11 [1,0,7,5,4,0,3,10,6,2] [] [] t130879 = true := by
  decide +kernel
def t130878 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t130878_ok : checkTreeNode 11 72 11 [1,0,7,5,4,10,3,0,6,2] [] [] t130878 = true := by
  decide +kernel
def t130877 : CertTree := (.advance 0 2 t167467)
theorem t130877_ok : checkTreeNode 11 72 11 [1,10,7,5,4,0,3,0,6,2] [] [] t130877 = true := by
  dsimp only [t130877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167467_ok]
  decide +kernel
def t130876 : CertTree := (.dual 9999 [(667,p 0x15290726398a1cc4162082),(666,p 0x15290722398a1cc4122082),(1334,p 0x1084)] [])
theorem t130876_ok : checkTreeNode 11 72 11 [1,0,7,5,4,0,3,0,6,2] [10] [] t130876 = true := by
  decide +kernel
def t130875 : CertTree := (.branch false t167463 [(2,t167464),(5,t167465),(7,t167466)])
theorem t130875_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,3,0,8,2] [] [] t130875 = true := by
  dsimp only [t130875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167463_ok,t167464_ok,t167465_ok,t167466_ok]
  decide +kernel
def t130874 : CertTree := (.advance 6 8 t167462)
theorem t130874_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,3,8,10,2] [] [] t130874 = true := by
  dsimp only [t130874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167462_ok]
  decide +kernel
def t130873 : CertTree := (.advance 6 8 t167461)
theorem t130873_ok : checkTreeNode 11 72 11 [1,6,0,5,4,10,3,8,0,2] [] [] t130873 = true := by
  dsimp only [t130873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167461_ok]
  decide +kernel
def t130872 : CertTree := (.advance 6 8 t167460)
theorem t130872_ok : checkTreeNode 11 72 11 [1,6,10,5,4,0,3,8,0,2] [] [] t130872 = true := by
  dsimp only [t130872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167460_ok]
  decide +kernel
def t130871 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t130871_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,3,8,0,2] [10] [] t130871 = true := by
  decide +kernel
def t130870 : CertTree := (.conflictDup 4 6 8 10)
theorem t130870_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,3,0,10,2] [] [] t130870 = true := by
  decide +kernel
def t130869 : CertTree := (.advance 5 7 t167459)
theorem t130869_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,3,10,0,2] [] [] t130869 = true := by
  dsimp only [t130869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167459_ok]
  decide +kernel
def t130868 : CertTree := (.conflictDup 2 4 4 7)
theorem t130868_ok : checkTreeNode 11 72 11 [1,6,10,5,4,8,3,0,0,2] [] [] t130868 = true := by
  decide +kernel
def t130867 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t130867_ok : checkTreeNode 11 72 11 [1,6,0,5,4,8,3,0,0,2] [10] [] t130867 = true := by
  decide +kernel
def t130866 : CertTree := (.advance 3 5 t167458)
theorem t130866_ok : checkTreeNode 11 72 11 [1,9,5,7,4,0,3,0,6,2] [] [] t130866 = true := by
  dsimp only [t130866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167458_ok]
  decide +kernel
def t130865 : CertTree := (.conflictDup 1 3 8 10)
theorem t130865_ok : checkTreeNode 11 72 11 [1,7,5,0,4,0,3,6,10,2] [] [] t130865 = true := by
  decide +kernel
def t130864 : CertTree := (.conflictDup 0 3 5 7)
theorem t130864_ok : checkTreeNode 11 72 11 [1,7,5,0,4,10,3,6,0,2] [] [] t130864 = true := by
  decide +kernel
def t130863 : CertTree := (.branch false t167455 [(5,t167456),(8,t167457)])
theorem t130863_ok : checkTreeNode 11 72 11 [1,7,5,10,4,0,3,6,0,2] [] [] t130863 = true := by
  dsimp only [t130863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167455_ok,t167456_ok,t167457_ok]
  decide +kernel
def t130862 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t130862_ok : checkTreeNode 11 72 11 [1,7,5,0,4,0,3,6,0,2] [10] [] t130862 = true := by
  decide +kernel
def t130861 : CertTree := (.advance 1 3 t167454)
theorem t130861_ok : checkTreeNode 11 72 11 [1,6,5,9,4,0,3,0,8,2] [] [] t130861 = true := by
  dsimp only [t130861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167454_ok]
  decide +kernel
def t130860 : CertTree := (.conflictDup 4 7 7 10)
theorem t130860_ok : checkTreeNode 11 72 11 [1,5,0,0,4,10,3,8,7,2] [] [] t130860 = true := by
  decide +kernel
def t130859 : CertTree := (.advance 6 8 t167453)
theorem t130859_ok : checkTreeNode 11 72 11 [1,5,0,10,4,0,3,8,7,2] [] [] t130859 = true := by
  dsimp only [t130859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167453_ok]
  decide +kernel
def t130858 : CertTree := (.conflictDup 1 3 7 9)
theorem t130858_ok : checkTreeNode 11 72 11 [1,5,10,0,4,0,3,8,7,2] [] [] t130858 = true := by
  decide +kernel
def t130857 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t130857_ok : checkTreeNode 11 72 11 [1,5,0,0,4,0,3,8,7,2] [10] [] t130857 = true := by
  decide +kernel
def t130856 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t130856_ok : checkTreeNode 11 72 11 [1,5,0,0,4,8,3,10,7,2] [] [] t130856 = true := by
  decide +kernel
def t130855 : CertTree := (.advance 5 7 t167452)
theorem t130855_ok : checkTreeNode 11 72 11 [1,5,0,10,4,8,3,0,7,2] [] [] t130855 = true := by
  dsimp only [t130855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167452_ok]
  decide +kernel
def t130854 : CertTree := (.conflictDup 1 3 4 7)
theorem t130854_ok : checkTreeNode 11 72 11 [1,5,10,0,4,8,3,0,7,2] [] [] t130854 = true := by
  decide +kernel
def t130853 : CertTree := (.dual 10001 [(1667,p 0xa90838b1c318818c2),(833,p 0x10840b1c318818c2),(2500,p 0x21081618c6)] [])
theorem t130853_ok : checkTreeNode 11 72 11 [1,5,0,0,4,8,3,0,7,2] [10] [] t130853 = true := by
  decide +kernel
def t130852 : CertTree := (.branch false t167449 [(2,t167450),(5,t167451)])
theorem t130852_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,3,10,7,2] [] [] t130852 = true := by
  dsimp only [t130852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167449_ok,t167450_ok,t167451_ok]
  decide +kernel
def t130851 : CertTree := (.branch false t167446 [(2,t167447),(7,t167448)])
theorem t130851_ok : checkTreeNode 11 72 11 [1,5,0,8,4,10,3,0,7,2] [] [] t130851 = true := by
  dsimp only [t130851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167446_ok,t167447_ok,t167448_ok]
  decide +kernel
def t130850 : CertTree := (.branch false t167443 [(5,t167444),(7,t167445)])
theorem t130850_ok : checkTreeNode 11 72 11 [1,5,10,8,4,0,3,0,7,2] [] [] t130850 = true := by
  dsimp only [t130850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167443_ok,t167444_ok,t167445_ok]
  decide +kernel
def t130849 : CertTree := (.branch false t167439 [(2,t167440),(5,t167441),(7,t167442)])
theorem t130849_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,3,0,7,2] [10] [] t130849 = true := by
  dsimp only [t130849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167439_ok,t167440_ok,t167441_ok,t167442_ok]
  decide +kernel
def t130848 : CertTree := (.conflictDup 1 3 6 8)
theorem t130848_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,3,10,7,2] [] [] t130848 = true := by
  decide +kernel
def t130847 : CertTree := (.conflictDup 1 3 5 7)
theorem t130847_ok : checkTreeNode 11 72 11 [1,5,8,0,4,10,3,0,7,2] [] [] t130847 = true := by
  decide +kernel
def t130846 : CertTree := (.conflictDup 0 3 3 5)
theorem t130846_ok : checkTreeNode 11 72 11 [1,5,8,10,4,0,3,0,7,2] [] [] t130846 = true := by
  decide +kernel
def t130845 : CertTree := (.branch false t167435 [(3,t167436),(5,t167437),(7,t167438)])
theorem t130845_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,3,0,7,2] [10] [] t130845 = true := by
  dsimp only [t130845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167435_ok,t167436_ok,t167437_ok,t167438_ok]
  decide +kernel
def t130844 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t130844_ok : checkTreeNode 11 72 11 [1,5,0,0,4,0,3,10,7,2] [8] [] t130844 = true := by
  decide +kernel
def t130843 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t130843_ok : checkTreeNode 11 72 11 [1,5,0,0,4,10,3,0,7,2] [8] [] t130843 = true := by
  decide +kernel
def t130842 : CertTree := (.branch false t167431 [(2,t167432),(5,t167433),(7,t167434)])
theorem t130842_ok : checkTreeNode 11 72 11 [1,5,0,10,4,0,3,0,7,2] [8] [] t130842 = true := by
  dsimp only [t130842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167431_ok,t167432_ok,t167433_ok,t167434_ok]
  decide +kernel
def t130841 : CertTree := (.branch false t167427 [(3,t167428),(5,t167429),(7,t167430)])
theorem t130841_ok : checkTreeNode 11 72 11 [1,5,10,0,4,0,3,0,7,2] [8] [] t130841 = true := by
  dsimp only [t130841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167427_ok,t167428_ok,t167429_ok,t167430_ok]
  decide +kernel
def t130840 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t130840_ok : checkTreeNode 11 72 11 [1,5,0,0,4,0,3,0,7,2] [10,8] [] t130840 = true := by
  decide +kernel
def t130839 : CertTree := (.advance 5 7 t167426)
theorem t130839_ok : checkTreeNode 11 72 11 [1,5,0,9,4,8,3,7,0,2] [] [] t130839 = true := by
  dsimp only [t130839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167426_ok]
  decide +kernel
def t130838 : CertTree := (.advance 8 10 t167425)
theorem t130838_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,3,7,9,2] [] [] t130838 = true := by
  dsimp only [t130838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167425_ok]
  decide +kernel
def t130837 : CertTree := (.branch false t167422 [(5,t167423),(8,t167424)])
theorem t130837_ok : checkTreeNode 11 72 11 [1,5,9,8,4,0,3,7,0,2] [] [] t130837 = true := by
  dsimp only [t130837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167422_ok,t167423_ok,t167424_ok]
  decide +kernel
def t130836 : CertTree := (.advance 8 10 t167421)
theorem t130836_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,3,7,9,2] [] [] t130836 = true := by
  dsimp only [t130836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167421_ok]
  decide +kernel
def t130835 : CertTree := (.advance 3 5 t167420)
theorem t130835_ok : checkTreeNode 11 72 11 [1,5,0,7,4,0,3,9,8,2] [] [] t130835 = true := by
  dsimp only [t130835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167420_ok]
  decide +kernel
def t130834 : CertTree := (.advance 3 5 t167419)
theorem t130834_ok : checkTreeNode 11 72 11 [1,5,0,7,4,9,3,0,8,2] [] [] t130834 = true := by
  dsimp only [t130834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167419_ok]
  decide +kernel
def t130833 : CertTree := (.advance 3 5 t167418)
theorem t130833_ok : checkTreeNode 11 72 11 [1,5,9,7,4,0,3,0,8,2] [] [] t130833 = true := by
  dsimp only [t130833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167418_ok]
  decide +kernel
def t130832 : CertTree := (.conflictDup 6 8 8 10)
theorem t130832_ok : checkTreeNode 11 72 11 [1,5,8,7,4,0,3,9,10,2] [] [] t130832 = true := by
  decide +kernel
def t130831 : CertTree := (.conflictDup 1 3 5 7)
theorem t130831_ok : checkTreeNode 11 72 11 [1,5,8,7,4,10,3,9,0,2] [] [] t130831 = true := by
  decide +kernel
def t130830 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t130830_ok : checkTreeNode 11 72 11 [1,5,8,7,4,0,3,9,0,2] [10] [] t130830 = true := by
  decide +kernel
def t91207 : CertTree := (.advance 6 8 t130881)
theorem t91207_ok : checkTreeNode 11 72 10 [1,0,0,5,4,0,3,7,6,2] [] [] t91207 = true := by
  dsimp only [t91207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130881_ok]
  decide +kernel
def t91206 : CertTree := (.advance 5 7 t130880)
theorem t91206_ok : checkTreeNode 11 72 10 [1,0,0,5,4,7,3,0,6,2] [] [] t91206 = true := by
  dsimp only [t91206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130880_ok]
  decide +kernel
def t91205 : CertTree := (.branch false t130876 [(1,t130877),(5,t130878),(7,t130879)])
theorem t91205_ok : checkTreeNode 11 72 10 [1,0,7,5,4,0,3,0,6,2] [] [] t91205 = true := by
  dsimp only [t91205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130876_ok,t130877_ok,t130878_ok,t130879_ok]
  decide +kernel
def t91204 : CertTree := (.advance 8 10 t130875)
theorem t91204_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,3,0,8,2] [] [] t91204 = true := by
  dsimp only [t91204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130875_ok]
  decide +kernel
def t91203 : CertTree := (.branch false t130871 [(2,t130872),(5,t130873),(8,t130874)])
theorem t91203_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,3,8,0,2] [] [] t91203 = true := by
  dsimp only [t91203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130871_ok,t130872_ok,t130873_ok,t130874_ok]
  decide +kernel
def t91202 : CertTree := (.branch false t130867 [(2,t130868),(7,t130869),(8,t130870)])
theorem t91202_ok : checkTreeNode 11 72 10 [1,6,0,5,4,8,3,0,0,2] [] [] t91202 = true := by
  dsimp only [t91202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130867_ok,t130868_ok,t130869_ok,t130870_ok]
  decide +kernel
def t91201 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t91201_ok : checkTreeNode 11 72 10 [1,0,5,0,4,7,3,9,6,2] [] [] t91201 = true := by
  decide +kernel
def t91200 : CertTree := (.conflictDup 2 4 4 7)
theorem t91200_ok : checkTreeNode 11 72 10 [1,0,5,9,4,7,3,0,6,2] [] [] t91200 = true := by
  decide +kernel
def t91199 : CertTree := (.conflictDup 0 2 5 7)
theorem t91199_ok : checkTreeNode 11 72 10 [1,9,5,0,4,7,3,0,6,2] [] [] t91199 = true := by
  decide +kernel
def t91198 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1883122082),(1,p 0x10840a1082)] [])
theorem t91198_ok : checkTreeNode 11 72 10 [1,0,5,0,4,7,3,0,6,2] [9] [] t91198 = true := by
  decide +kernel
def t91197 : CertTree := (.conflictDup 2 4 6 8)
theorem t91197_ok : checkTreeNode 11 72 10 [1,0,5,7,4,0,3,9,6,2] [] [] t91197 = true := by
  decide +kernel
def t91196 : CertTree := (.conflictDup 2 4 5 7)
theorem t91196_ok : checkTreeNode 11 72 10 [1,0,5,7,4,9,3,0,6,2] [] [] t91196 = true := by
  decide +kernel
def t91195 : CertTree := (.advance 0 2 t130866)
theorem t91195_ok : checkTreeNode 11 72 10 [1,9,5,7,4,0,3,0,6,2] [] [] t91195 = true := by
  dsimp only [t91195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130866_ok]
  decide +kernel
def t91194 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t91194_ok : checkTreeNode 11 72 10 [1,0,5,7,4,0,3,0,6,2] [9] [] t91194 = true := by
  decide +kernel
def t91193 : CertTree := (.branch false t130862 [(3,t130863),(5,t130864),(8,t130865)])
theorem t91193_ok : checkTreeNode 11 72 10 [1,7,5,0,4,0,3,6,0,2] [] [] t91193 = true := by
  dsimp only [t91193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130862_ok,t130863_ok,t130864_ok,t130865_ok]
  decide +kernel
def t91192 : CertTree := (.conflictDup 0 3 6 8)
theorem t91192_ok : checkTreeNode 11 72 10 [1,6,5,0,4,0,3,9,8,2] [] [] t91192 = true := by
  decide +kernel
def t91191 : CertTree := (.conflictDup 0 3 5 7)
theorem t91191_ok : checkTreeNode 11 72 10 [1,6,5,0,4,9,3,0,8,2] [] [] t91191 = true := by
  decide +kernel
def t91190 : CertTree := (.advance 8 10 t130861)
theorem t91190_ok : checkTreeNode 11 72 10 [1,6,5,9,4,0,3,0,8,2] [] [] t91190 = true := by
  dsimp only [t91190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130861_ok]
  decide +kernel
def t91189 : CertTree := (.dual 10000 [(588,p 0x2a520e44731468a41852082902),(1177,p 0xa90838f1cc5162106),(588,p 0x22420e3c63142908)] [])
theorem t91189_ok : checkTreeNode 11 72 10 [1,6,5,0,4,0,3,0,8,2] [9] [] t91189 = true := by
  decide +kernel
def t91188 : CertTree := (.branch false t130857 [(2,t130858),(3,t130859),(5,t130860)])
theorem t91188_ok : checkTreeNode 11 72 10 [1,5,0,0,4,0,3,8,7,2] [] [] t91188 = true := by
  dsimp only [t91188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130857_ok,t130858_ok,t130859_ok,t130860_ok]
  decide +kernel
def t91187 : CertTree := (.branch false t130853 [(2,t130854),(3,t130855),(7,t130856)])
theorem t91187_ok : checkTreeNode 11 72 10 [1,5,0,0,4,8,3,0,7,2] [] [] t91187 = true := by
  dsimp only [t91187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130853_ok,t130854_ok,t130855_ok,t130856_ok]
  decide +kernel
def t91186 : CertTree := (.branch false t130849 [(2,t130850),(5,t130851),(7,t130852)])
theorem t91186_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,3,0,7,2] [] [] t91186 = true := by
  dsimp only [t91186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130849_ok,t130850_ok,t130851_ok,t130852_ok]
  decide +kernel
def t91185 : CertTree := (.branch false t130845 [(3,t130846),(5,t130847),(7,t130848)])
theorem t91185_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,3,0,7,2] [] [] t91185 = true := by
  dsimp only [t91185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130845_ok,t130846_ok,t130847_ok,t130848_ok]
  decide +kernel
def t91184 : CertTree := (.branch false t130840 [(2,t130841),(3,t130842),(5,t130843),(7,t130844)])
theorem t91184_ok : checkTreeNode 11 72 10 [1,5,0,0,4,0,3,0,7,2] [8] [] t91184 = true := by
  dsimp only [t91184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130840_ok,t130841_ok,t130842_ok,t130843_ok,t130844_ok]
  decide +kernel
def t91183 : CertTree := (.conflictDup 5 7 8 10)
theorem t91183_ok : checkTreeNode 11 72 10 [1,5,0,0,4,8,3,7,9,2] [] [] t91183 = true := by
  decide +kernel
def t91182 : CertTree := (.advance 6 8 t130839)
theorem t91182_ok : checkTreeNode 11 72 10 [1,5,0,9,4,8,3,7,0,2] [] [] t91182 = true := by
  dsimp only [t91182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130839_ok]
  decide +kernel
def t91181 : CertTree := (.conflictDup 0 3 4 7)
theorem t91181_ok : checkTreeNode 11 72 10 [1,5,9,0,4,8,3,7,0,2] [] [] t91181 = true := by
  decide +kernel
def t91180 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t91180_ok : checkTreeNode 11 72 10 [1,5,0,0,4,8,3,7,0,2] [9] [] t91180 = true := by
  decide +kernel
def t91179 : CertTree := (.advance 6 8 t130838)
theorem t91179_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,3,7,9,2] [] [] t91179 = true := by
  dsimp only [t91179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130838_ok]
  decide +kernel
def t91178 : CertTree := (.conflictDup 3 5 5 7)
theorem t91178_ok : checkTreeNode 11 72 10 [1,5,0,8,4,9,3,7,0,2] [] [] t91178 = true := by
  decide +kernel
def t91177 : CertTree := (.advance 6 8 t130837)
theorem t91177_ok : checkTreeNode 11 72 10 [1,5,9,8,4,0,3,7,0,2] [] [] t91177 = true := by
  dsimp only [t91177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130837_ok]
  decide +kernel
def t91176 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91176_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,3,7,0,2] [9] [] t91176 = true := by
  decide +kernel
def t91175 : CertTree := (.advance 6 8 t130836)
theorem t91175_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,3,7,9,2] [] [] t91175 = true := by
  dsimp only [t91175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130836_ok]
  decide +kernel
def t91174 : CertTree := (.conflictDup 1 3 4 6)
theorem t91174_ok : checkTreeNode 11 72 10 [1,5,8,0,4,9,3,7,0,2] [] [] t91174 = true := by
  decide +kernel
def t91173 : CertTree := (.conflictDup 1 3 3 5)
theorem t91173_ok : checkTreeNode 11 72 10 [1,5,8,9,4,0,3,7,0,2] [] [] t91173 = true := by
  decide +kernel
def t91172 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t91172_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,3,7,0,2] [9] [] t91172 = true := by
  decide +kernel
def t91171 : CertTree := (.conflictDup 4 6 8 10)
theorem t91171_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,3,0,9,2] [] [] t91171 = true := by
  decide +kernel
def t91170 : CertTree := (.conflictDup 3 5 6 8)
theorem t91170_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,3,9,0,2] [] [] t91170 = true := by
  decide +kernel
def t91169 : CertTree := (.conflictDup 1 3 4 7)
theorem t91169_ok : checkTreeNode 11 72 10 [1,5,9,8,4,7,3,0,0,2] [] [] t91169 = true := by
  decide +kernel
def t91168 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t91168_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,3,0,0,2] [9] [] t91168 = true := by
  decide +kernel
def t91167 : CertTree := (.advance 8 10 t130835)
theorem t91167_ok : checkTreeNode 11 72 10 [1,5,0,7,4,0,3,9,8,2] [] [] t91167 = true := by
  dsimp only [t91167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130835_ok]
  decide +kernel
def t91166 : CertTree := (.advance 8 10 t130834)
theorem t91166_ok : checkTreeNode 11 72 10 [1,5,0,7,4,9,3,0,8,2] [] [] t91166 = true := by
  dsimp only [t91166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130834_ok]
  decide +kernel
def t91165 : CertTree := (.advance 8 10 t130833)
theorem t91165_ok : checkTreeNode 11 72 10 [1,5,9,7,4,0,3,0,8,2] [] [] t91165 = true := by
  dsimp only [t91165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130833_ok]
  decide +kernel
def t91164 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t91164_ok : checkTreeNode 11 72 10 [1,5,0,7,4,0,3,0,8,2] [9] [] t91164 = true := by
  decide +kernel
def t91163 : CertTree := (.conflictDup 3 5 8 10)
theorem t91163_ok : checkTreeNode 11 72 10 [1,5,8,7,4,0,3,0,9,2] [] [] t91163 = true := by
  decide +kernel
def t91162 : CertTree := (.branch false t130830 [(5,t130831),(8,t130832)])
theorem t91162_ok : checkTreeNode 11 72 10 [1,5,8,7,4,0,3,9,0,2] [] [] t91162 = true := by
  dsimp only [t91162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130830_ok,t130831_ok,t130832_ok]
  decide +kernel
def t91161 : CertTree := (.conflictDup 1 3 4 6)
theorem t91161_ok : checkTreeNode 11 72 10 [1,5,8,7,4,9,3,0,0,2] [] [] t91161 = true := by
  decide +kernel
def t91160 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t91160_ok : checkTreeNode 11 72 10 [1,5,8,7,4,0,3,0,0,2] [9] [] t91160 = true := by
  decide +kernel
def t91159 : CertTree := (.conflictDup 1 3 6 8)
theorem t91159_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,3,9,8,2] [] [] t91159 = true := by
  decide +kernel
def t91158 : CertTree := (.conflictDup 1 3 5 7)
theorem t91158_ok : checkTreeNode 11 72 10 [1,5,7,0,4,9,3,0,8,2] [] [] t91158 = true := by
  decide +kernel
def t91157 : CertTree := (.conflictDup 0 3 3 5)
theorem t91157_ok : checkTreeNode 11 72 10 [1,5,7,9,4,0,3,0,8,2] [] [] t91157 = true := by
  decide +kernel
def t91156 : CertTree := (.dual 10000 [(588,p 0x2a520e44731468a41852082902),(1177,p 0xa90838f1cc5162106),(588,p 0x22420e3c63142908)] [])
theorem t91156_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,3,0,8,2] [9] [] t91156 = true := by
  decide +kernel
def t91155 : CertTree := (.conflictDup 6 8 8 10)
theorem t91155_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,3,8,9,2] [] [] t91155 = true := by
  decide +kernel
def t91154 : CertTree := (.conflictDup 1 3 5 7)
theorem t91154_ok : checkTreeNode 11 72 10 [1,5,7,0,4,9,3,8,0,2] [] [] t91154 = true := by
  decide +kernel
def t91153 : CertTree := (.conflictDup 0 3 3 5)
theorem t91153_ok : checkTreeNode 11 72 10 [1,5,7,9,4,0,3,8,0,2] [] [] t91153 = true := by
  decide +kernel
def t91152 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t91152_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,3,8,0,2] [9] [] t91152 = true := by
  decide +kernel
def t55087 : CertTree := (.advance 3 5 t91207)
theorem t55087_ok : checkTreeNode 11 72 9 [1,0,0,5,4,0,3,7,6,2] [] [] t55087 = true := by
  dsimp only [t55087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91207_ok]
  decide +kernel
def t55086 : CertTree := (.advance 3 5 t91206)
theorem t55086_ok : checkTreeNode 11 72 9 [1,0,0,5,4,7,3,0,6,2] [] [] t55086 = true := by
  dsimp only [t55086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91206_ok]
  decide +kernel
def t55085 : CertTree := (.advance 3 5 t91205)
theorem t55085_ok : checkTreeNode 11 72 9 [1,0,7,5,4,0,3,0,6,2] [] [] t55085 = true := by
  dsimp only [t55085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91205_ok]
  decide +kernel
def t55084 : CertTree := (.conflictDup 6 8 8 10)
theorem t55084_ok : checkTreeNode 11 72 9 [1,0,6,5,4,0,3,7,8,2] [] [] t55084 = true := by
  decide +kernel
def t55083 : CertTree := (.conflictDup 2 4 5 7)
theorem t55083_ok : checkTreeNode 11 72 9 [1,0,6,5,4,8,3,7,0,2] [] [] t55083 = true := by
  decide +kernel
def t55082 : CertTree := (.conflictDup 0 2 3 5)
theorem t55082_ok : checkTreeNode 11 72 9 [1,8,6,5,4,0,3,7,0,2] [] [] t55082 = true := by
  decide +kernel
def t55081 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t55081_ok : checkTreeNode 11 72 9 [1,0,6,5,4,0,3,7,0,2] [8] [] t55081 = true := by
  decide +kernel
def t55080 : CertTree := (.advance 3 5 t91204)
theorem t55080_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,3,0,8,2] [] [] t55080 = true := by
  dsimp only [t55080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91204_ok]
  decide +kernel
def t55079 : CertTree := (.advance 3 5 t91203)
theorem t55079_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,3,8,0,2] [] [] t55079 = true := by
  dsimp only [t55079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91203_ok]
  decide +kernel
def t55078 : CertTree := (.advance 3 5 t91202)
theorem t55078_ok : checkTreeNode 11 72 9 [1,6,0,5,4,8,3,0,0,2] [] [] t55078 = true := by
  dsimp only [t55078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91202_ok]
  decide +kernel
def t55077 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t55077_ok : checkTreeNode 11 72 9 [1,6,8,5,4,0,3,0,0,2] [] [] t55077 = true := by
  decide +kernel
def t55076 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t55076_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,3,0,0,2] [8] [] t55076 = true := by
  decide +kernel
def t55075 : CertTree := (.branch false t91198 [(1,t91199),(3,t91200),(7,t91201)])
theorem t55075_ok : checkTreeNode 11 72 9 [1,0,5,0,4,7,3,0,6,2] [] [] t55075 = true := by
  dsimp only [t55075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91198_ok,t91199_ok,t91200_ok,t91201_ok]
  decide +kernel
def t55074 : CertTree := (.branch false t91194 [(1,t91195),(5,t91196),(7,t91197)])
theorem t55074_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,3,0,6,2] [] [] t55074 = true := by
  dsimp only [t55074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91194_ok,t91195_ok,t91196_ok,t91197_ok]
  decide +kernel
def t55073 : CertTree := (.conflictDup 5 7 8 10)
theorem t55073_ok : checkTreeNode 11 72 9 [1,0,5,0,4,7,3,6,8,2] [] [] t55073 = true := by
  decide +kernel
def t55072 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t55072_ok : checkTreeNode 11 72 9 [1,0,5,8,4,7,3,6,0,2] [] [] t55072 = true := by
  decide +kernel
def t55071 : CertTree := (.conflictDup 0 2 6 8)
theorem t55071_ok : checkTreeNode 11 72 9 [1,8,5,0,4,7,3,6,0,2] [] [] t55071 = true := by
  decide +kernel
def t55070 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t55070_ok : checkTreeNode 11 72 9 [1,0,5,0,4,7,3,6,0,2] [8] [] t55070 = true := by
  decide +kernel
def t55069 : CertTree := (.conflictDup 2 5 7 10)
theorem t55069_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,3,6,8,2] [] [] t55069 = true := by
  decide +kernel
def t55068 : CertTree := (.conflictDup 3 5 5 7)
theorem t55068_ok : checkTreeNode 11 72 9 [1,0,5,7,4,8,3,6,0,2] [] [] t55068 = true := by
  decide +kernel
def t55067 : CertTree := (.conflictDup 0 2 6 8)
theorem t55067_ok : checkTreeNode 11 72 9 [1,8,5,7,4,0,3,6,0,2] [] [] t55067 = true := by
  decide +kernel
def t55066 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t55066_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,3,6,0,2] [8] [] t55066 = true := by
  decide +kernel
def t55065 : CertTree := (.advance 6 8 t91193)
theorem t55065_ok : checkTreeNode 11 72 9 [1,7,5,0,4,0,3,6,0,2] [] [] t55065 = true := by
  dsimp only [t55065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91193_ok]
  decide +kernel
def t55064 : CertTree := (.conflictDup 2 5 7 9)
theorem t55064_ok : checkTreeNode 11 72 9 [1,0,5,6,4,0,3,8,7,2] [] [] t55064 = true := by
  decide +kernel
def t55063 : CertTree := (.conflictDup 2 4 5 7)
theorem t55063_ok : checkTreeNode 11 72 9 [1,0,5,6,4,8,3,0,7,2] [] [] t55063 = true := by
  decide +kernel
def t55062 : CertTree := (.conflictDup 0 2 8 10)
theorem t55062_ok : checkTreeNode 11 72 9 [1,8,5,6,4,0,3,0,7,2] [] [] t55062 = true := by
  decide +kernel
def t55061 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t55061_ok : checkTreeNode 11 72 9 [1,0,5,6,4,0,3,0,7,2] [8] [] t55061 = true := by
  decide +kernel
def t55060 : CertTree := (.branch false t91189 [(3,t91190),(5,t91191),(7,t91192)])
theorem t55060_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,3,0,8,2] [] [] t55060 = true := by
  dsimp only [t55060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91189_ok,t91190_ok,t91191_ok,t91192_ok]
  decide +kernel
def t55059 : CertTree := (.conflictDup 1 3 6 8)
theorem t55059_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,3,8,0,2] [] [] t55059 = true := by
  decide +kernel
def t55058 : CertTree := (.conflictDup 1 3 5 7)
theorem t55058_ok : checkTreeNode 11 72 9 [1,6,5,0,4,8,3,0,0,2] [] [] t55058 = true := by
  decide +kernel
def t55057 : CertTree := (.conflictDup 0 3 3 5)
theorem t55057_ok : checkTreeNode 11 72 9 [1,6,5,8,4,0,3,0,0,2] [] [] t55057 = true := by
  decide +kernel
def t55056 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t55056_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,3,0,0,2] [8] [] t55056 = true := by
  decide +kernel
def t55055 : CertTree := (.advance 8 10 t91188)
theorem t55055_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,3,8,7,2] [] [] t55055 = true := by
  dsimp only [t55055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91188_ok]
  decide +kernel
def t55054 : CertTree := (.advance 8 10 t91187)
theorem t55054_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,3,0,7,2] [] [] t55054 = true := by
  dsimp only [t55054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91187_ok]
  decide +kernel
def t55053 : CertTree := (.advance 8 10 t91186)
theorem t55053_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,3,0,7,2] [] [] t55053 = true := by
  dsimp only [t55053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91186_ok]
  decide +kernel
def t55052 : CertTree := (.advance 8 10 t91185)
theorem t55052_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,3,0,7,2] [] [] t55052 = true := by
  dsimp only [t55052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91185_ok]
  decide +kernel
def t55051 : CertTree := (.advance 8 10 t91184)
theorem t55051_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,3,0,7,2] [8] [] t55051 = true := by
  dsimp only [t55051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91184_ok]
  decide +kernel
def t55050 : CertTree := (.conflictDup 6 8 8 10)
theorem t55050_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,3,7,8,2] [] [] t55050 = true := by
  decide +kernel
def t55049 : CertTree := (.branch false t91180 [(2,t91181),(3,t91182),(8,t91183)])
theorem t55049_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,3,7,0,2] [] [] t55049 = true := by
  dsimp only [t55049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91180_ok,t91181_ok,t91182_ok,t91183_ok]
  decide +kernel
def t55048 : CertTree := (.branch false t91176 [(2,t91177),(5,t91178),(8,t91179)])
theorem t55048_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,3,7,0,2] [] [] t55048 = true := by
  dsimp only [t55048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91176_ok,t91177_ok,t91178_ok,t91179_ok]
  decide +kernel
def t55047 : CertTree := (.branch false t91172 [(3,t91173),(5,t91174),(8,t91175)])
theorem t55047_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,3,7,0,2] [] [] t55047 = true := by
  dsimp only [t55047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91172_ok,t91173_ok,t91174_ok,t91175_ok]
  decide +kernel
def t55046 : CertTree := (.dual 10002 [(741,p 0xa94940a49c990628f2c518828c2),(1111,p 0x54a4a078c628b1c318818c2),(370,p 0x94a42108)] [])
theorem t55046_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,3,7,0,2] [8] [] t55046 = true := by
  decide +kernel
def t55045 : CertTree := (.conflictDup 5 7 8 10)
theorem t55045_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,3,0,8,2] [] [] t55045 = true := by
  decide +kernel
def t55044 : CertTree := (.conflictDup 4 6 6 8)
theorem t55044_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,3,8,0,2] [] [] t55044 = true := by
  decide +kernel
def t55043 : CertTree := (.branch false t91168 [(2,t91169),(7,t91170),(8,t91171)])
theorem t55043_ok : checkTreeNode 11 72 9 [1,5,0,8,4,7,3,0,0,2] [] [] t55043 = true := by
  dsimp only [t55043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91168_ok,t91169_ok,t91170_ok,t91171_ok]
  decide +kernel
def t55042 : CertTree := (.conflictDup 0 3 4 7)
theorem t55042_ok : checkTreeNode 11 72 9 [1,5,8,0,4,7,3,0,0,2] [] [] t55042 = true := by
  decide +kernel
def t55041 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t55041_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,3,0,0,2] [8] [] t55041 = true := by
  decide +kernel
def t55040 : CertTree := (.branch false t91164 [(2,t91165),(5,t91166),(7,t91167)])
theorem t55040_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,3,0,8,2] [] [] t55040 = true := by
  dsimp only [t55040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91164_ok,t91165_ok,t91166_ok,t91167_ok]
  decide +kernel
def t55039 : CertTree := (.conflictDup 3 5 6 8)
theorem t55039_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,3,8,0,2] [] [] t55039 = true := by
  decide +kernel
def t55038 : CertTree := (.conflictDup 3 5 5 7)
theorem t55038_ok : checkTreeNode 11 72 9 [1,5,0,7,4,8,3,0,0,2] [] [] t55038 = true := by
  decide +kernel
def t55037 : CertTree := (.branch false t91160 [(5,t91161),(7,t91162),(8,t91163)])
theorem t55037_ok : checkTreeNode 11 72 9 [1,5,8,7,4,0,3,0,0,2] [] [] t55037 = true := by
  dsimp only [t55037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91160_ok,t91161_ok,t91162_ok,t91163_ok]
  decide +kernel
def t55036 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t55036_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,3,0,0,2] [8] [] t55036 = true := by
  decide +kernel
def t55035 : CertTree := (.branch false t91156 [(3,t91157),(5,t91158),(7,t91159)])
theorem t55035_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,3,0,8,2] [] [] t55035 = true := by
  dsimp only [t55035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91156_ok,t91157_ok,t91158_ok,t91159_ok]
  decide +kernel
def t55034 : CertTree := (.branch false t91152 [(3,t91153),(5,t91154),(8,t91155)])
theorem t55034_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,3,8,0,2] [] [] t55034 = true := by
  dsimp only [t55034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91152_ok,t91153_ok,t91154_ok,t91155_ok]
  decide +kernel
def t55033 : CertTree := (.conflictDup 1 3 4 6)
theorem t55033_ok : checkTreeNode 11 72 9 [1,5,7,0,4,8,3,0,0,2] [] [] t55033 = true := by
  decide +kernel
def t55032 : CertTree := (.conflictDup 1 3 3 5)
theorem t55032_ok : checkTreeNode 11 72 9 [1,5,7,8,4,0,3,0,0,2] [] [] t55032 = true := by
  decide +kernel
def t55031 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t55031_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,3,0,0,2] [8] [] t55031 = true := by
  decide +kernel
def t28418 : CertTree := (.advance 8 10 t55087)
theorem t28418_ok : checkTreeNode 11 72 8 [1,0,0,5,4,0,3,7,6,2] [] [] t28418 = true := by
  dsimp only [t28418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55087_ok]
  decide +kernel
def t28417 : CertTree := (.advance 8 10 t55086)
theorem t28417_ok : checkTreeNode 11 72 8 [1,0,0,5,4,7,3,0,6,2] [] [] t28417 = true := by
  dsimp only [t28417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55086_ok]
  decide +kernel
def t28416 : CertTree := (.advance 8 10 t55085)
theorem t28416_ok : checkTreeNode 11 72 8 [1,0,7,5,4,0,3,0,6,2] [] [] t28416 = true := by
  dsimp only [t28416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55085_ok]
  decide +kernel
def t28415 : CertTree := (.conflictDup 0 2 8 10)
theorem t28415_ok : checkTreeNode 11 72 8 [1,7,0,5,4,0,3,0,6,2] [] [] t28415 = true := by
  decide +kernel
def t28414 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t28414_ok : checkTreeNode 11 72 8 [1,0,0,5,4,0,3,0,6,2] [7] [] t28414 = true := by
  decide +kernel
def t28413 : CertTree := (.conflictDup 3 5 8 10)
theorem t28413_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,3,0,7,2] [] [] t28413 = true := by
  decide +kernel
def t28412 : CertTree := (.branch false t55081 [(1,t55082),(5,t55083),(8,t55084)])
theorem t28412_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,3,7,0,2] [] [] t28412 = true := by
  dsimp only [t28412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55081_ok,t55082_ok,t55083_ok,t55084_ok]
  decide +kernel
def t28411 : CertTree := (.conflictDup 2 4 4 6)
theorem t28411_ok : checkTreeNode 11 72 8 [1,0,6,5,4,7,3,0,0,2] [] [] t28411 = true := by
  decide +kernel
def t28410 : CertTree := (.dual 5 [(1,p 0x55321071e318a),(1,p 0x1544841c398c)] [])
theorem t28410_ok : checkTreeNode 11 72 8 [1,7,6,5,4,0,3,0,0,2] [] [] t28410 = true := by
  decide +kernel
def t28409 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t28409_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,3,0,0,2] [7] [] t28409 = true := by
  decide +kernel
def t28408 : CertTree := (.branch false t55076 [(2,t55077),(5,t55078),(7,t55079),(8,t55080)])
theorem t28408_ok : checkTreeNode 11 72 8 [1,6,0,5,4,0,3,0,0,2] [] [] t28408 = true := by
  dsimp only [t28408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55076_ok,t55077_ok,t55078_ok,t55079_ok,t55080_ok]
  decide +kernel
def t28407 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t28407_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,3,7,6,2] [] [] t28407 = true := by
  decide +kernel
def t28406 : CertTree := (.advance 8 10 t55075)
theorem t28406_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,3,0,6,2] [] [] t28406 = true := by
  dsimp only [t28406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55075_ok]
  decide +kernel
def t28405 : CertTree := (.advance 8 10 t55074)
theorem t28405_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,3,0,6,2] [] [] t28405 = true := by
  dsimp only [t28405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55074_ok]
  decide +kernel
def t28404 : CertTree := (.conflictDup 0 2 8 10)
theorem t28404_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,3,0,6,2] [] [] t28404 = true := by
  decide +kernel
def t28403 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d1483122082),(1,p 0x4c841c78e628b10830e1882)] [])
theorem t28403_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,3,0,6,2] [7] [] t28403 = true := by
  decide +kernel
def t28402 : CertTree := (.conflictDup 6 8 8 10)
theorem t28402_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,3,6,7,2] [] [] t28402 = true := by
  decide +kernel
def t28401 : CertTree := (.branch false t55070 [(1,t55071),(3,t55072),(8,t55073)])
theorem t28401_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,3,6,0,2] [] [] t28401 = true := by
  dsimp only [t28401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55070_ok,t55071_ok,t55072_ok,t55073_ok]
  decide +kernel
def t28400 : CertTree := (.branch false t55066 [(1,t55067),(5,t55068),(8,t55069)])
theorem t28400_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,3,6,0,2] [] [] t28400 = true := by
  dsimp only [t28400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55066_ok,t55067_ok,t55068_ok,t55069_ok]
  decide +kernel
def t28399 : CertTree := (.advance 0 2 t55065)
theorem t28399_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,3,6,0,2] [] [] t28399 = true := by
  dsimp only [t28399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55065_ok]
  decide +kernel
def t28398 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t28398_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,3,6,0,2] [7] [] t28398 = true := by
  decide +kernel
def t28397 : CertTree := (.conflictDup 5 7 8 10)
theorem t28397_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,3,0,7,2] [] [] t28397 = true := by
  decide +kernel
def t28396 : CertTree := (.conflictDup 4 6 6 8)
theorem t28396_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,3,7,0,2] [] [] t28396 = true := by
  decide +kernel
def t28395 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t28395_ok : checkTreeNode 11 72 8 [1,0,5,7,4,6,3,0,0,2] [] [] t28395 = true := by
  decide +kernel
def t28394 : CertTree := (.conflictDup 0 3 4 7)
theorem t28394_ok : checkTreeNode 11 72 8 [1,7,5,0,4,6,3,0,0,2] [] [] t28394 = true := by
  decide +kernel
def t28393 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t28393_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,3,0,0,2] [7] [] t28393 = true := by
  decide +kernel
def t28392 : CertTree := (.branch false t55061 [(1,t55062),(5,t55063),(7,t55064)])
theorem t28392_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,3,0,7,2] [] [] t28392 = true := by
  dsimp only [t28392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55061_ok,t55062_ok,t55063_ok,t55064_ok]
  decide +kernel
def t28391 : CertTree := (.conflictDup 3 5 6 8)
theorem t28391_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,3,7,0,2] [] [] t28391 = true := by
  decide +kernel
def t28390 : CertTree := (.conflictDup 3 5 5 7)
theorem t28390_ok : checkTreeNode 11 72 8 [1,0,5,6,4,7,3,0,0,2] [] [] t28390 = true := by
  decide +kernel
def t28389 : CertTree := (.dual 5 [(1,p 0x55321071e318a),(1,p 0x1544841c398c)] [])
theorem t28389_ok : checkTreeNode 11 72 8 [1,7,5,6,4,0,3,0,0,2] [] [] t28389 = true := by
  decide +kernel
def t28388 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t28388_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,3,0,0,2] [7] [] t28388 = true := by
  decide +kernel
def t28387 : CertTree := (.branch false t55056 [(3,t55057),(5,t55058),(7,t55059),(8,t55060)])
theorem t28387_ok : checkTreeNode 11 72 8 [1,6,5,0,4,0,3,0,0,2] [] [] t28387 = true := by
  dsimp only [t28387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55056_ok,t55057_ok,t55058_ok,t55059_ok,t55060_ok]
  decide +kernel
def t28386 : CertTree := (.branch false t55051 [(2,t55052),(3,t55053),(5,t55054),(7,t55055)])
theorem t28386_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,3,0,7,2] [] [] t28386 = true := by
  dsimp only [t28386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55051_ok,t55052_ok,t55053_ok,t55054_ok,t55055_ok]
  decide +kernel
def t28385 : CertTree := (.branch false t55046 [(2,t55047),(3,t55048),(5,t55049),(8,t55050)])
theorem t28385_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,3,7,0,2] [] [] t28385 = true := by
  dsimp only [t28385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55046_ok,t55047_ok,t55048_ok,t55049_ok,t55050_ok]
  decide +kernel
def t28384 : CertTree := (.branch false t55041 [(2,t55042),(3,t55043),(7,t55044),(8,t55045)])
theorem t28384_ok : checkTreeNode 11 72 8 [1,5,0,0,4,7,3,0,0,2] [] [] t28384 = true := by
  dsimp only [t28384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55041_ok,t55042_ok,t55043_ok,t55044_ok,t55045_ok]
  decide +kernel
def t28383 : CertTree := (.branch false t55036 [(2,t55037),(5,t55038),(7,t55039),(8,t55040)])
theorem t28383_ok : checkTreeNode 11 72 8 [1,5,0,7,4,0,3,0,0,2] [] [] t28383 = true := by
  dsimp only [t28383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55036_ok,t55037_ok,t55038_ok,t55039_ok,t55040_ok]
  decide +kernel
def t28382 : CertTree := (.branch false t55031 [(3,t55032),(5,t55033),(7,t55034),(8,t55035)])
theorem t28382_ok : checkTreeNode 11 72 8 [1,5,7,0,4,0,3,0,0,2] [] [] t28382 = true := by
  dsimp only [t28382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55031_ok,t55032_ok,t55033_ok,t55034_ok,t55035_ok]
  decide +kernel
def t28381 : CertTree := (.dual 10000 [(833,p 0x1554a41c890628f2c518828c2),(834,p 0x1554841c78e628b1c318818c2)] [])
theorem t28381_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,3,0,0,2] [7] [] t28381 = true := by
  decide +kernel
def t11813 : CertTree := (.branch false t28414 [(1,t28415),(2,t28416),(5,t28417),(7,t28418)])
theorem t11813_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,3,0,6,2] [] [] t11813 = true := by
  dsimp only [t11813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28414_ok,t28415_ok,t28416_ok,t28417_ok,t28418_ok]
  decide +kernel
def t11812 : CertTree := (.conflictDup 3 5 6 8)
theorem t11812_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,3,6,0,2] [] [] t11812 = true := by
  decide +kernel
def t11811 : CertTree := (.conflictDup 3 5 5 7)
theorem t11811_ok : checkTreeNode 11 72 7 [1,0,0,5,4,6,3,0,0,2] [] [] t11811 = true := by
  decide +kernel
def t11810 : CertTree := (.branch false t28409 [(1,t28410),(5,t28411),(7,t28412),(8,t28413)])
theorem t11810_ok : checkTreeNode 11 72 7 [1,0,6,5,4,0,3,0,0,2] [] [] t11810 = true := by
  dsimp only [t11810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28409_ok,t28410_ok,t28411_ok,t28412_ok,t28413_ok]
  decide +kernel
def t11809 : CertTree := (.advance 0 2 t28408)
theorem t11809_ok : checkTreeNode 11 72 7 [1,6,0,5,4,0,3,0,0,2] [] [] t11809 = true := by
  dsimp only [t11809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28408_ok]
  decide +kernel
def t11808 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t11808_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,3,0,0,2] [6] [] t11808 = true := by
  decide +kernel
def t11807 : CertTree := (.branch false t28403 [(1,t28404),(3,t28405),(5,t28406),(7,t28407)])
theorem t11807_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,3,0,6,2] [] [] t11807 = true := by
  dsimp only [t11807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28403_ok,t28404_ok,t28405_ok,t28406_ok,t28407_ok]
  decide +kernel
def t11806 : CertTree := (.branch false t28398 [(1,t28399),(3,t28400),(5,t28401),(8,t28402)])
theorem t11806_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,3,6,0,2] [] [] t11806 = true := by
  dsimp only [t11806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28398_ok,t28399_ok,t28400_ok,t28401_ok,t28402_ok]
  decide +kernel
def t11805 : CertTree := (.branch false t28393 [(1,t28394),(3,t28395),(7,t28396),(8,t28397)])
theorem t11805_ok : checkTreeNode 11 72 7 [1,0,5,0,4,6,3,0,0,2] [] [] t11805 = true := by
  dsimp only [t11805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28393_ok,t28394_ok,t28395_ok,t28396_ok,t28397_ok]
  decide +kernel
def t11804 : CertTree := (.branch false t28388 [(1,t28389),(5,t28390),(7,t28391),(8,t28392)])
theorem t11804_ok : checkTreeNode 11 72 7 [1,0,5,6,4,0,3,0,0,2] [] [] t11804 = true := by
  dsimp only [t11804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28388_ok,t28389_ok,t28390_ok,t28391_ok,t28392_ok]
  decide +kernel
def t11803 : CertTree := (.advance 0 2 t28387)
theorem t11803_ok : checkTreeNode 11 72 7 [1,6,5,0,4,0,3,0,0,2] [] [] t11803 = true := by
  dsimp only [t11803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28387_ok]
  decide +kernel
def t11802 : CertTree := (.dual 5001 [(682,p 0x1554a41c88e628d1483122082),(227,p 0x1521081e398a10840e1882)] [])
theorem t11802_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,3,0,0,2] [6] [] t11802 = true := by
  decide +kernel
def t11801 : CertTree := (.branch false t28381 [(2,t28382),(3,t28383),(5,t28384),(7,t28385),(8,t28386)])
theorem t11801_ok : checkTreeNode 11 72 7 [1,5,0,0,4,0,3,0,0,2] [] [] t11801 = true := by
  dsimp only [t11801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28381_ok,t28382_ok,t28383_ok,t28384_ok,t28385_ok,t28386_ok]
  decide +kernel
def t3728 : CertTree := (.branch false t11808 [(1,t11809),(2,t11810),(5,t11811),(7,t11812),(8,t11813)])
theorem t3728_ok : checkTreeNode 11 72 6 [1,0,0,5,4,0,3,0,0,2] [] [] t3728 = true := by
  dsimp only [t3728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11808_ok,t11809_ok,t11810_ok,t11811_ok,t11812_ok,t11813_ok]
  decide +kernel
def t3727 : CertTree := (.branch false t11802 [(1,t11803),(3,t11804),(5,t11805),(7,t11806),(8,t11807)])
theorem t3727_ok : checkTreeNode 11 72 6 [1,0,5,0,4,0,3,0,0,2] [] [] t3727 = true := by
  dsimp only [t3727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11802_ok,t11803_ok,t11804_ok,t11805_ok,t11806_ok,t11807_ok]
  decide +kernel
def t3726 : CertTree := (.advance 0 2 t11801)
theorem t3726_ok : checkTreeNode 11 72 6 [1,5,0,0,4,0,3,0,0,2] [] [] t3726 = true := by
  dsimp only [t3726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11801_ok]
  decide +kernel
end Pure11L72
