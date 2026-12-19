import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228320 : CertTree := (.conflictDup 0 3 6 9)
theorem t228320_ok : checkTreeNode 11 72 16 [2,4,15,10,1,12,7,9,5,3] [] [] t228320 = true := by
  decide +kernel
def t228319 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t228319_ok : checkTreeNode 11 72 16 [2,4,0,10,1,12,7,9,5,3] [15] [] t228319 = true := by
  decide +kernel
def t228318 : CertTree := (.conflictDup 0 3 7 9)
theorem t228318_ok : checkTreeNode 11 72 16 [2,4,14,11,1,9,7,15,5,3] [13] [] t228318 = true := by
  decide +kernel
def t228317 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228317_ok : checkTreeNode 11 72 16 [2,4,14,11,1,9,7,0,5,3] [15,13] [] t228317 = true := by
  decide +kernel
def t225459 : CertTree := (.conflictDup 3 6 6 9)
theorem t225459_ok : checkTreeNode 11 72 15 [2,8,0,5,1,14,7,4,9,3] [] [] t225459 = true := by
  decide +kernel
def t225458 : CertTree := (.conflictDup 2 5 6 9)
theorem t225458_ok : checkTreeNode 11 72 15 [2,8,14,5,1,0,7,4,9,3] [] [] t225458 = true := by
  decide +kernel
def t225457 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t225457_ok : checkTreeNode 11 72 15 [2,8,0,5,1,0,7,4,9,3] [14] [] t225457 = true := by
  decide +kernel
def t225456 : CertTree := (.conflictDup 2 6 6 9)
theorem t225456_ok : checkTreeNode 11 72 15 [2,0,5,11,1,7,14,4,6,3] [] [] t225456 = true := by
  decide +kernel
def t225455 : CertTree := (.conflictDup 1 3 3 6)
theorem t225455_ok : checkTreeNode 11 72 15 [2,14,5,11,1,7,0,4,6,3] [] [] t225455 = true := by
  decide +kernel
def t225454 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t225454_ok : checkTreeNode 11 72 15 [2,0,5,11,1,7,0,4,6,3] [14] [] t225454 = true := by
  decide +kernel
def t225453 : CertTree := (.conflictDup 5 7 8 10)
theorem t225453_ok : checkTreeNode 11 72 15 [2,5,6,0,1,9,8,4,14,3] [] [] t225453 = true := by
  decide +kernel
def t225452 : CertTree := (.conflictDup 2 5 5 8)
theorem t225452_ok : checkTreeNode 11 72 15 [2,5,6,14,1,9,8,4,0,3] [] [] t225452 = true := by
  decide +kernel
def t225451 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t225451_ok : checkTreeNode 11 72 15 [2,5,6,0,1,9,8,4,0,3] [14] [] t225451 = true := by
  decide +kernel
def t225435 : CertTree := (.conflictDup 3 5 7 10)
theorem t225435_ok : checkTreeNode 11 72 15 [2,4,13,14,1,9,11,7,5,3] [] [] t225435 = true := by
  decide +kernel
def t225434 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t225434_ok : checkTreeNode 11 72 15 [2,4,13,0,1,9,11,7,5,3] [14] [] t225434 = true := by
  decide +kernel
def t225433 : CertTree := (.branch false t228319 [(2,t228320)])
theorem t225433_ok : checkTreeNode 11 72 15 [2,4,0,10,1,12,7,9,5,3] [] [] t225433 = true := by
  dsimp only [t225433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228319_ok,t228320_ok]
  decide +kernel
def t225432 : CertTree := (.conflictDup 3 6 6 8)
theorem t225432_ok : checkTreeNode 11 72 15 [2,4,0,11,1,9,7,14,5,3] [13] [] t225432 = true := by
  decide +kernel
def t225431 : CertTree := (.branch false t228317 [(7,t228318)])
theorem t225431_ok : checkTreeNode 11 72 15 [2,4,14,11,1,9,7,0,5,3] [13] [] t225431 = true := by
  dsimp only [t225431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228317_ok,t228318_ok]
  decide +kernel
def t225430 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t225430_ok : checkTreeNode 11 72 15 [2,4,0,11,1,9,7,0,5,3] [14,13] [] t225430 = true := by
  decide +kernel
def t225429 : CertTree := (.conflictDup 4 7 7 9)
theorem t225429_ok : checkTreeNode 11 72 15 [2,4,0,9,1,11,7,14,5,3] [13] [] t225429 = true := by
  decide +kernel
def t225428 : CertTree := (.conflictDup 1 3 5 7)
theorem t225428_ok : checkTreeNode 11 72 15 [2,4,14,9,1,11,7,0,5,3] [13] [] t225428 = true := by
  decide +kernel
def t225427 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t225427_ok : checkTreeNode 11 72 15 [2,4,0,9,1,11,7,0,5,3] [14,13] [] t225427 = true := by
  decide +kernel
def t219510 : CertTree := (.branch false t225457 [(2,t225458),(5,t225459)])
theorem t219510_ok : checkTreeNode 11 72 14 [2,8,0,5,1,0,7,4,9,3] [] [] t219510 = true := by
  dsimp only [t219510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225457_ok,t225458_ok,t225459_ok]
  decide +kernel
def t219509 : CertTree := (.conflictDup 4 6 6 8)
theorem t219509_ok : checkTreeNode 11 72 14 [2,7,0,5,1,13,10,4,8,3] [] [] t219509 = true := by
  decide +kernel
def t219508 : CertTree := (.conflictDup 1 4 6 10)
theorem t219508_ok : checkTreeNode 11 72 14 [2,7,13,5,1,0,10,4,8,3] [] [] t219508 = true := by
  decide +kernel
def t219507 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219507_ok : checkTreeNode 11 72 14 [2,7,0,5,1,0,10,4,8,3] [13] [] t219507 = true := by
  decide +kernel
def t219506 : CertTree := (.branch false t225454 [(1,t225455),(6,t225456)])
theorem t219506_ok : checkTreeNode 11 72 14 [2,0,5,11,1,7,0,4,6,3] [] [] t219506 = true := by
  dsimp only [t219506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225454_ok,t225455_ok,t225456_ok]
  decide +kernel
def t219505 : CertTree := (.branch false t225451 [(3,t225452),(8,t225453)])
theorem t219505_ok : checkTreeNode 11 72 14 [2,5,6,0,1,9,8,4,0,3] [] [] t219505 = true := by
  dsimp only [t219505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225451_ok,t225452_ok,t225453_ok]
  decide +kernel
def t219472 : CertTree := (.conflictDup 3 6 6 10)
theorem t219472_ok : checkTreeNode 11 72 14 [2,4,0,13,1,10,9,7,5,3] [] [] t219472 = true := by
  decide +kernel
def t219471 : CertTree := (.conflictDup 0 3 5 7)
theorem t219471_ok : checkTreeNode 11 72 14 [2,4,13,0,1,10,9,7,5,3] [] [] t219471 = true := by
  decide +kernel
def t219470 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219470_ok : checkTreeNode 11 72 14 [2,4,0,0,1,10,9,7,5,3] [13] [] t219470 = true := by
  decide +kernel
def t219469 : CertTree := (.conflictDup 3 6 6 10)
theorem t219469_ok : checkTreeNode 11 72 14 [2,4,0,10,1,13,9,7,5,3] [] [] t219469 = true := by
  decide +kernel
def t219468 : CertTree := (.conflictDup 2 5 6 10)
theorem t219468_ok : checkTreeNode 11 72 14 [2,4,13,10,1,0,9,7,5,3] [] [] t219468 = true := by
  decide +kernel
def t219467 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t219467_ok : checkTreeNode 11 72 14 [2,4,0,10,1,0,9,7,5,3] [13] [] t219467 = true := by
  decide +kernel
def t219466 : CertTree := (.conflictDup 3 6 6 9)
theorem t219466_ok : checkTreeNode 11 72 14 [2,4,0,13,1,9,11,7,5,3] [] [] t219466 = true := by
  decide +kernel
def t219465 : CertTree := (.branch false t225434 [(3,t225435)])
theorem t219465_ok : checkTreeNode 11 72 14 [2,4,13,0,1,9,11,7,5,3] [] [] t219465 = true := by
  dsimp only [t219465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225434_ok,t225435_ok]
  decide +kernel
def t219464 : CertTree := (.dual 2 [(1,p 0x1618c6)] [])
theorem t219464_ok : checkTreeNode 11 72 14 [2,4,0,0,1,9,11,7,5,3] [13] [] t219464 = true := by
  decide +kernel
def t219463 : CertTree := (.conflictDup 3 6 6 9)
theorem t219463_ok : checkTreeNode 11 72 14 [2,4,0,9,1,13,11,7,5,3] [] [] t219463 = true := by
  decide +kernel
def t219462 : CertTree := (.conflictDup 1 4 6 10)
theorem t219462_ok : checkTreeNode 11 72 14 [2,4,13,9,1,0,11,7,5,3] [] [] t219462 = true := by
  decide +kernel
def t219461 : CertTree := (.dual 9999 [(769,p 0x3c731431882c518828c2),(3077,p 0x34631418c6)] [])
theorem t219461_ok : checkTreeNode 11 72 14 [2,4,0,9,1,0,11,7,5,3] [13] [] t219461 = true := by
  decide +kernel
def t219460 : CertTree := (.advance 7 9 t225433)
theorem t219460_ok : checkTreeNode 11 72 14 [2,4,0,10,1,12,7,9,5,3] [] [] t219460 = true := by
  dsimp only [t219460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225433_ok]
  decide +kernel
def t219459 : CertTree := (.conflictDup 4 6 7 9)
theorem t219459_ok : checkTreeNode 11 72 14 [2,4,0,10,1,13,7,9,5,3] [12] [] t219459 = true := by
  decide +kernel
def t219458 : CertTree := (.conflictDup 1 3 7 10)
theorem t219458_ok : checkTreeNode 11 72 14 [2,4,13,10,1,0,7,9,5,3] [12] [] t219458 = true := by
  decide +kernel
def t219457 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219457_ok : checkTreeNode 11 72 14 [2,4,0,10,1,0,7,9,5,3] [13,12] [] t219457 = true := by
  decide +kernel
def t219456 : CertTree := (.conflictDup 3 6 7 10)
theorem t219456_ok : checkTreeNode 11 72 14 [2,4,0,11,1,9,7,13,5,3] [] [] t219456 = true := by
  decide +kernel
def t219455 : CertTree := (.conflictDup 1 3 4 7)
theorem t219455_ok : checkTreeNode 11 72 14 [2,4,13,11,1,9,7,0,5,3] [] [] t219455 = true := by
  decide +kernel
def t219454 : CertTree := (.branch false t225430 [(2,t225431),(7,t225432)])
theorem t219454_ok : checkTreeNode 11 72 14 [2,4,0,11,1,9,7,0,5,3] [13] [] t219454 = true := by
  dsimp only [t219454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225430_ok,t225431_ok,t225432_ok]
  decide +kernel
def t219453 : CertTree := (.conflictDup 3 6 6 9)
theorem t219453_ok : checkTreeNode 11 72 14 [2,4,0,9,1,13,7,11,5,3] [12] [] t219453 = true := by
  decide +kernel
def t219452 : CertTree := (.conflictDup 0 3 7 10)
theorem t219452_ok : checkTreeNode 11 72 14 [2,4,13,9,1,0,7,11,5,3] [12] [] t219452 = true := by
  decide +kernel
def t219451 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219451_ok : checkTreeNode 11 72 14 [2,4,0,9,1,0,7,11,5,3] [13,12] [] t219451 = true := by
  decide +kernel
def t219450 : CertTree := (.conflictDup 3 6 7 10)
theorem t219450_ok : checkTreeNode 11 72 14 [2,4,0,9,1,11,7,13,5,3] [] [] t219450 = true := by
  decide +kernel
def t219449 : CertTree := (.conflictDup 0 3 4 7)
theorem t219449_ok : checkTreeNode 11 72 14 [2,4,13,9,1,11,7,0,5,3] [] [] t219449 = true := by
  decide +kernel
def t219448 : CertTree := (.branch false t225427 [(2,t225428),(7,t225429)])
theorem t219448_ok : checkTreeNode 11 72 14 [2,4,0,9,1,11,7,0,5,3] [13] [] t219448 = true := by
  dsimp only [t219448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225427_ok,t225428_ok,t225429_ok]
  decide +kernel
def t206299 : CertTree := (.advance 7 9 t219510)
theorem t206299_ok : checkTreeNode 11 72 13 [2,8,0,5,1,0,7,4,9,3] [] [] t206299 = true := by
  dsimp only [t206299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219510_ok]
  decide +kernel
def t206298 : CertTree := (.branch false t219507 [(2,t219508),(5,t219509)])
theorem t206298_ok : checkTreeNode 11 72 13 [2,7,0,5,1,0,10,4,8,3] [] [] t206298 = true := by
  dsimp only [t206298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219507_ok,t219508_ok,t219509_ok]
  decide +kernel
def t206297 : CertTree := (.advance 7 10 t219506)
theorem t206297_ok : checkTreeNode 11 72 13 [2,0,5,11,1,7,0,4,6,3] [] [] t206297 = true := by
  dsimp only [t206297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219506_ok]
  decide +kernel
def t206296 : CertTree := (.conflictDup 5 7 7 10)
theorem t206296_ok : checkTreeNode 11 72 13 [2,5,0,8,1,12,6,4,11,3] [] [] t206296 = true := by
  decide +kernel
def t206295 : CertTree := (.conflictDup 2 5 6 9)
theorem t206295_ok : checkTreeNode 11 72 13 [2,5,12,8,1,0,6,4,11,3] [] [] t206295 = true := by
  decide +kernel
def t206294 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206294_ok : checkTreeNode 11 72 13 [2,5,0,8,1,0,6,4,11,3] [12] [] t206294 = true := by
  decide +kernel
def t206293 : CertTree := (.advance 0 3 t219505)
theorem t206293_ok : checkTreeNode 11 72 13 [2,5,6,0,1,9,8,4,0,3] [] [] t206293 = true := by
  dsimp only [t206293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219505_ok]
  decide +kernel
def t206292 : CertTree := (.conflictDup 4 7 7 10)
theorem t206292_ok : checkTreeNode 11 72 13 [2,5,6,0,1,8,10,4,12,3] [] [] t206292 = true := by
  decide +kernel
def t206291 : CertTree := (.conflictDup 2 4 5 7)
theorem t206291_ok : checkTreeNode 11 72 13 [2,5,6,12,1,8,10,4,0,3] [] [] t206291 = true := by
  decide +kernel
def t206290 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206290_ok : checkTreeNode 11 72 13 [2,5,6,0,1,8,10,4,0,3] [12] [] t206290 = true := by
  decide +kernel
def t206200 : CertTree := (.branch false t219470 [(2,t219471),(3,t219472)])
theorem t206200_ok : checkTreeNode 11 72 13 [2,4,0,0,1,10,9,7,5,3] [] [] t206200 = true := by
  dsimp only [t206200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219470_ok,t219471_ok,t219472_ok]
  decide +kernel
def t206199 : CertTree := (.branch false t219467 [(2,t219468),(5,t219469)])
theorem t206199_ok : checkTreeNode 11 72 13 [2,4,0,10,1,0,9,7,5,3] [] [] t206199 = true := by
  dsimp only [t206199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219467_ok,t219468_ok,t219469_ok]
  decide +kernel
def t206198 : CertTree := (.branch false t219464 [(2,t219465),(3,t219466)])
theorem t206198_ok : checkTreeNode 11 72 13 [2,4,0,0,1,9,11,7,5,3] [] [] t206198 = true := by
  dsimp only [t206198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219464_ok,t219465_ok,t219466_ok]
  decide +kernel
def t206197 : CertTree := (.branch false t219461 [(2,t219462),(5,t219463)])
theorem t206197_ok : checkTreeNode 11 72 13 [2,4,0,9,1,0,11,7,5,3] [] [] t206197 = true := by
  dsimp only [t206197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219461_ok,t219462_ok,t219463_ok]
  decide +kernel
def t206196 : CertTree := (.advance 4 6 t219460)
theorem t206196_ok : checkTreeNode 11 72 13 [2,4,0,10,1,12,7,9,5,3] [] [] t206196 = true := by
  dsimp only [t206196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219460_ok]
  decide +kernel
def t206195 : CertTree := (.conflictDup 1 3 6 8)
theorem t206195_ok : checkTreeNode 11 72 13 [2,4,12,10,1,0,7,9,5,3] [] [] t206195 = true := by
  decide +kernel
def t206194 : CertTree := (.branch false t219457 [(2,t219458),(5,t219459)])
theorem t206194_ok : checkTreeNode 11 72 13 [2,4,0,10,1,0,7,9,5,3] [12] [] t206194 = true := by
  dsimp only [t206194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219457_ok,t219458_ok,t219459_ok]
  decide +kernel
def t206193 : CertTree := (.branch false t219454 [(2,t219455),(7,t219456)])
theorem t206193_ok : checkTreeNode 11 72 13 [2,4,0,11,1,9,7,0,5,3] [] [] t206193 = true := by
  dsimp only [t206193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219454_ok,t219455_ok,t219456_ok]
  decide +kernel
def t206192 : CertTree := (.conflictDup 5 7 7 10)
theorem t206192_ok : checkTreeNode 11 72 13 [2,4,0,9,1,12,7,11,5,3] [] [] t206192 = true := by
  decide +kernel
def t206191 : CertTree := (.conflictDup 1 3 7 9)
theorem t206191_ok : checkTreeNode 11 72 13 [2,4,12,9,1,0,7,11,5,3] [] [] t206191 = true := by
  decide +kernel
def t206190 : CertTree := (.branch false t219451 [(2,t219452),(5,t219453)])
theorem t206190_ok : checkTreeNode 11 72 13 [2,4,0,9,1,0,7,11,5,3] [12] [] t206190 = true := by
  dsimp only [t206190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219451_ok,t219452_ok,t219453_ok]
  decide +kernel
def t206189 : CertTree := (.branch false t219448 [(2,t219449),(7,t219450)])
theorem t206189_ok : checkTreeNode 11 72 13 [2,4,0,9,1,11,7,0,5,3] [] [] t206189 = true := by
  dsimp only [t206189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219448_ok,t219449_ok,t219450_ok]
  decide +kernel
def t206188 : CertTree := (.conflictDup 2 4 7 10)
theorem t206188_ok : checkTreeNode 11 72 13 [2,4,11,9,1,0,7,12,5,3] [] [] t206188 = true := by
  decide +kernel
def t206187 : CertTree := (.conflictDup 2 4 4 7)
theorem t206187_ok : checkTreeNode 11 72 13 [2,4,11,9,1,12,7,0,5,3] [] [] t206187 = true := by
  decide +kernel
def t206186 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t206186_ok : checkTreeNode 11 72 13 [2,4,11,9,1,0,7,0,5,3] [12] [] t206186 = true := by
  decide +kernel
def t206185 : CertTree := (.conflictDup 5 7 7 9)
theorem t206185_ok : checkTreeNode 11 72 13 [2,4,9,0,1,10,7,12,5,3] [] [] t206185 = true := by
  decide +kernel
def t206184 : CertTree := (.conflictDup 1 3 3 5)
theorem t206184_ok : checkTreeNode 11 72 13 [2,4,9,12,1,10,7,0,5,3] [] [] t206184 = true := by
  decide +kernel
def t206183 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t206183_ok : checkTreeNode 11 72 13 [2,4,9,0,1,10,7,0,5,3] [12] [] t206183 = true := by
  decide +kernel
def t206182 : CertTree := (.conflictDup 2 5 7 10)
theorem t206182_ok : checkTreeNode 11 72 13 [2,4,9,10,1,0,7,12,5,3] [] [] t206182 = true := by
  decide +kernel
def t206181 : CertTree := (.conflictDup 2 4 5 7)
theorem t206181_ok : checkTreeNode 11 72 13 [2,4,9,10,1,12,7,0,5,3] [] [] t206181 = true := by
  decide +kernel
def t206180 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206180_ok : checkTreeNode 11 72 13 [2,4,9,10,1,0,7,0,5,3] [12] [] t206180 = true := by
  decide +kernel
def t206179 : CertTree := (.conflictDup 0 3 4 6)
theorem t206179_ok : checkTreeNode 11 72 13 [2,4,7,0,1,12,10,9,5,3] [] [] t206179 = true := by
  decide +kernel
def t206178 : CertTree := (.conflictDup 1 5 6 9)
theorem t206178_ok : checkTreeNode 11 72 13 [2,4,7,12,1,0,10,9,5,3] [] [] t206178 = true := by
  decide +kernel
def t206177 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t206177_ok : checkTreeNode 11 72 13 [2,4,7,0,1,0,10,9,5,3] [12] [] t206177 = true := by
  decide +kernel
def t206176 : CertTree := (.conflictDup 0 3 4 6)
theorem t206176_ok : checkTreeNode 11 72 13 [2,4,7,0,1,12,9,10,5,3] [] [] t206176 = true := by
  decide +kernel
def t206175 : CertTree := (.conflictDup 1 5 6 9)
theorem t206175_ok : checkTreeNode 11 72 13 [2,4,7,12,1,0,9,10,5,3] [] [] t206175 = true := by
  decide +kernel
def t206174 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t206174_ok : checkTreeNode 11 72 13 [2,4,7,0,1,0,9,10,5,3] [12] [] t206174 = true := by
  decide +kernel
def t181568 : CertTree := (.advance 8 10 t206299)
theorem t181568_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,7,4,9,3] [] [] t181568 = true := by
  dsimp only [t181568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206299_ok]
  decide +kernel
def t181567 : CertTree := (.advance 7 9 t206298)
theorem t181567_ok : checkTreeNode 11 72 12 [2,7,0,5,1,0,10,4,8,3] [] [] t181567 = true := by
  dsimp only [t181567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206298_ok]
  decide +kernel
def t181566 : CertTree := (.conflictDup 3 6 7 10)
theorem t181566_ok : checkTreeNode 11 72 12 [2,7,0,5,1,11,8,4,10,3] [] [] t181566 = true := by
  decide +kernel
def t181565 : CertTree := (.conflictDup 2 5 7 10)
theorem t181565_ok : checkTreeNode 11 72 12 [2,7,11,5,1,0,8,4,10,3] [] [] t181565 = true := by
  decide +kernel
def t181564 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181564_ok : checkTreeNode 11 72 12 [2,7,0,5,1,0,8,4,10,3] [11] [] t181564 = true := by
  decide +kernel
def t181563 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t181563_ok : checkTreeNode 11 72 12 [2,0,5,0,1,7,11,4,6,3] [] [] t181563 = true := by
  decide +kernel
def t181562 : CertTree := (.advance 3 5 t206297)
theorem t181562_ok : checkTreeNode 11 72 12 [2,0,5,11,1,7,0,4,6,3] [] [] t181562 = true := by
  dsimp only [t181562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206297_ok]
  decide +kernel
def t181561 : CertTree := (.conflictDup 0 2 7 10)
theorem t181561_ok : checkTreeNode 11 72 12 [2,11,5,0,1,7,0,4,6,3] [] [] t181561 = true := by
  decide +kernel
def t181560 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t181560_ok : checkTreeNode 11 72 12 [2,0,5,0,1,7,0,4,6,3] [11] [] t181560 = true := by
  decide +kernel
def t181559 : CertTree := (.branch false t206294 [(2,t206295),(5,t206296)])
theorem t181559_ok : checkTreeNode 11 72 12 [2,5,0,8,1,0,6,4,11,3] [] [] t181559 = true := by
  dsimp only [t181559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206294_ok,t206295_ok,t206296_ok]
  decide +kernel
def t181558 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t181558_ok : checkTreeNode 11 72 12 [2,5,0,8,1,11,6,4,0,3] [] [] t181558 = true := by
  decide +kernel
def t181557 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t181557_ok : checkTreeNode 11 72 12 [2,5,11,8,1,0,6,4,0,3] [] [] t181557 = true := by
  decide +kernel
def t181556 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t181556_ok : checkTreeNode 11 72 12 [2,5,0,8,1,0,6,4,0,3] [11] [] t181556 = true := by
  decide +kernel
def t181555 : CertTree := (.advance 6 8 t206293)
theorem t181555_ok : checkTreeNode 11 72 12 [2,5,6,0,1,9,8,4,0,3] [] [] t181555 = true := by
  dsimp only [t181555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206293_ok]
  decide +kernel
def t181554 : CertTree := (.branch false t206290 [(3,t206291),(8,t206292)])
theorem t181554_ok : checkTreeNode 11 72 12 [2,5,6,0,1,8,10,4,0,3] [] [] t181554 = true := by
  dsimp only [t181554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206290_ok,t206291_ok,t206292_ok]
  decide +kernel
def t181423 : CertTree := (.advance 7 9 t206200)
theorem t181423_ok : checkTreeNode 11 72 12 [2,4,0,0,1,10,9,7,5,3] [] [] t181423 = true := by
  dsimp only [t181423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206200_ok]
  decide +kernel
def t181422 : CertTree := (.advance 7 9 t206199)
theorem t181422_ok : checkTreeNode 11 72 12 [2,4,0,10,1,0,9,7,5,3] [] [] t181422 = true := by
  dsimp only [t181422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206199_ok]
  decide +kernel
def t181421 : CertTree := (.advance 7 9 t206198)
theorem t181421_ok : checkTreeNode 11 72 12 [2,4,0,0,1,9,11,7,5,3] [] [] t181421 = true := by
  dsimp only [t181421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206198_ok]
  decide +kernel
def t181420 : CertTree := (.conflictDup 3 5 7 9)
theorem t181420_ok : checkTreeNode 11 72 12 [2,4,0,11,1,9,0,7,5,3] [] [] t181420 = true := by
  decide +kernel
def t181419 : CertTree := (.conflictDup 1 3 7 10)
theorem t181419_ok : checkTreeNode 11 72 12 [2,4,11,0,1,9,0,7,5,3] [] [] t181419 = true := by
  decide +kernel
def t181418 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t181418_ok : checkTreeNode 11 72 12 [2,4,0,0,1,9,0,7,5,3] [11] [] t181418 = true := by
  decide +kernel
def t181417 : CertTree := (.advance 7 9 t206197)
theorem t181417_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,11,7,5,3] [] [] t181417 = true := by
  dsimp only [t181417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206197_ok]
  decide +kernel
def t181416 : CertTree := (.conflictDup 4 6 7 9)
theorem t181416_ok : checkTreeNode 11 72 12 [2,4,0,9,1,11,0,7,5,3] [] [] t181416 = true := by
  decide +kernel
def t181415 : CertTree := (.conflictDup 1 3 7 10)
theorem t181415_ok : checkTreeNode 11 72 12 [2,4,11,9,1,0,0,7,5,3] [] [] t181415 = true := by
  decide +kernel
def t181414 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t181414_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,0,7,5,3] [11] [] t181414 = true := by
  decide +kernel
def t181413 : CertTree := (.branch false t206194 [(2,t206195),(5,t206196)])
theorem t181413_ok : checkTreeNode 11 72 12 [2,4,0,10,1,0,7,9,5,3] [] [] t181413 = true := by
  dsimp only [t181413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206194_ok,t206195_ok,t206196_ok]
  decide +kernel
def t181412 : CertTree := (.conflictDup 5 7 7 9)
theorem t181412_ok : checkTreeNode 11 72 12 [2,4,0,0,1,9,7,11,5,3] [] [] t181412 = true := by
  decide +kernel
def t181411 : CertTree := (.advance 3 5 t206193)
theorem t181411_ok : checkTreeNode 11 72 12 [2,4,0,11,1,9,7,0,5,3] [] [] t181411 = true := by
  dsimp only [t181411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206193_ok]
  decide +kernel
def t181410 : CertTree := (.conflictDup 0 3 4 7)
theorem t181410_ok : checkTreeNode 11 72 12 [2,4,11,0,1,9,7,0,5,3] [] [] t181410 = true := by
  decide +kernel
def t181409 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t181409_ok : checkTreeNode 11 72 12 [2,4,0,0,1,9,7,0,5,3] [11] [] t181409 = true := by
  decide +kernel
def t181408 : CertTree := (.branch false t206190 [(2,t206191),(5,t206192)])
theorem t181408_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,7,11,5,3] [] [] t181408 = true := by
  dsimp only [t181408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206190_ok,t206191_ok,t206192_ok]
  decide +kernel
def t181407 : CertTree := (.advance 4 6 t206189)
theorem t181407_ok : checkTreeNode 11 72 12 [2,4,0,9,1,11,7,0,5,3] [] [] t181407 = true := by
  dsimp only [t181407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206189_ok]
  decide +kernel
def t181406 : CertTree := (.branch false t206186 [(5,t206187),(7,t206188)])
theorem t181406_ok : checkTreeNode 11 72 12 [2,4,11,9,1,0,7,0,5,3] [] [] t181406 = true := by
  dsimp only [t181406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206186_ok,t206187_ok,t206188_ok]
  decide +kernel
def t181405 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181405_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,7,0,5,3] [11] [] t181405 = true := by
  decide +kernel
def t181404 : CertTree := (.branch false t206183 [(3,t206184),(7,t206185)])
theorem t181404_ok : checkTreeNode 11 72 12 [2,4,9,0,1,10,7,0,5,3] [] [] t181404 = true := by
  dsimp only [t181404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206183_ok,t206184_ok,t206185_ok]
  decide +kernel
def t181403 : CertTree := (.branch false t206180 [(5,t206181),(7,t206182)])
theorem t181403_ok : checkTreeNode 11 72 12 [2,4,9,10,1,0,7,0,5,3] [] [] t181403 = true := by
  dsimp only [t181403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206180_ok,t206181_ok,t206182_ok]
  decide +kernel
def t181402 : CertTree := (.branch false t206177 [(3,t206178),(5,t206179)])
theorem t181402_ok : checkTreeNode 11 72 12 [2,4,7,0,1,0,10,9,5,3] [] [] t181402 = true := by
  dsimp only [t181402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206177_ok,t206178_ok,t206179_ok]
  decide +kernel
def t181401 : CertTree := (.branch false t206174 [(3,t206175),(5,t206176)])
theorem t181401_ok : checkTreeNode 11 72 12 [2,4,7,0,1,0,9,10,5,3] [] [] t181401 = true := by
  dsimp only [t181401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206174_ok,t206175_ok,t206176_ok]
  decide +kernel
def t148142 : CertTree := (.advance 6 8 t181568)
theorem t148142_ok : checkTreeNode 11 72 11 [2,8,0,5,1,0,7,4,9,3] [] [] t148142 = true := by
  dsimp only [t148142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181568_ok]
  decide +kernel
def t148141 : CertTree := (.conflictDup 3 6 8 10)
theorem t148141_ok : checkTreeNode 11 72 11 [2,9,0,5,1,7,0,4,10,3] [] [] t148141 = true := by
  decide +kernel
def t148140 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t148140_ok : checkTreeNode 11 72 11 [2,9,0,5,1,7,10,4,0,3] [] [] t148140 = true := by
  decide +kernel
def t148139 : CertTree := (.dual 10000 [(769,p 0x2a525044839839ca),(1346,p 0x1529282241cc),(385,p 0x1529281e39cc)] [])
theorem t148139_ok : checkTreeNode 11 72 11 [2,9,10,5,1,7,0,4,0,3] [] [] t148139 = true := by
  decide +kernel
def t148138 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t148138_ok : checkTreeNode 11 72 11 [2,9,0,5,1,7,0,4,0,3] [10] [] t148138 = true := by
  decide +kernel
def t148137 : CertTree := (.advance 8 10 t181567)
theorem t148137_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,10,4,8,3] [] [] t148137 = true := by
  dsimp only [t148137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181567_ok]
  decide +kernel
def t148136 : CertTree := (.conflictDup 4 6 8 10)
theorem t148136_ok : checkTreeNode 11 72 11 [2,7,0,5,1,10,0,4,8,3] [] [] t148136 = true := by
  decide +kernel
def t148135 : CertTree := (.conflictDup 2 4 7 10)
theorem t148135_ok : checkTreeNode 11 72 11 [2,7,10,5,1,0,0,4,8,3] [] [] t148135 = true := by
  decide +kernel
def t148134 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t148134_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,0,4,8,3] [10] [] t148134 = true := by
  decide +kernel
def t148133 : CertTree := (.branch false t181564 [(2,t181565),(5,t181566)])
theorem t148133_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,8,4,10,3] [] [] t148133 = true := by
  dsimp only [t148133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181564_ok,t181565_ok,t181566_ok]
  decide +kernel
def t148132 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t148132_ok : checkTreeNode 11 72 11 [2,7,0,5,1,10,8,4,0,3] [] [] t148132 = true := by
  decide +kernel
def t148131 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t148131_ok : checkTreeNode 11 72 11 [2,7,10,5,1,0,8,4,0,3] [] [] t148131 = true := by
  decide +kernel
def t148130 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148130_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,8,4,0,3] [10] [] t148130 = true := by
  decide +kernel
def t148129 : CertTree := (.branch false t181560 [(1,t181561),(3,t181562),(6,t181563)])
theorem t148129_ok : checkTreeNode 11 72 11 [2,0,5,0,1,7,0,4,6,3] [] [] t148129 = true := by
  dsimp only [t148129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181560_ok,t181561_ok,t181562_ok,t181563_ok]
  decide +kernel
def t148128 : CertTree := (.branch false t181556 [(2,t181557),(5,t181558),(8,t181559)])
theorem t148128_ok : checkTreeNode 11 72 11 [2,5,0,8,1,0,6,4,0,3] [] [] t148128 = true := by
  dsimp only [t148128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181556_ok,t181557_ok,t181558_ok,t181559_ok]
  decide +kernel
def t148127 : CertTree := (.advance 1 3 t181555)
theorem t148127_ok : checkTreeNode 11 72 11 [2,5,6,0,1,9,8,4,0,3] [] [] t148127 = true := by
  dsimp only [t148127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181555_ok]
  decide +kernel
def t148126 : CertTree := (.conflictDup 0 3 8 10)
theorem t148126_ok : checkTreeNode 11 72 11 [2,5,6,0,1,8,0,4,10,3] [] [] t148126 = true := by
  decide +kernel
def t148125 : CertTree := (.advance 1 3 t181554)
theorem t148125_ok : checkTreeNode 11 72 11 [2,5,6,0,1,8,10,4,0,3] [] [] t148125 = true := by
  dsimp only [t148125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181554_ok]
  decide +kernel
def t148124 : CertTree := (.conflictDup 1 3 3 5)
theorem t148124_ok : checkTreeNode 11 72 11 [2,5,6,10,1,8,0,4,0,3] [] [] t148124 = true := by
  decide +kernel
def t148123 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148123_ok : checkTreeNode 11 72 11 [2,5,6,0,1,8,0,4,0,3] [10] [] t148123 = true := by
  decide +kernel
def t147929 : CertTree := (.advance 4 6 t181423)
theorem t147929_ok : checkTreeNode 11 72 11 [2,4,0,0,1,10,9,7,5,3] [] [] t147929 = true := by
  dsimp only [t147929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181423_ok]
  decide +kernel
def t147928 : CertTree := (.advance 3 5 t181422)
theorem t147928_ok : checkTreeNode 11 72 11 [2,4,0,10,1,0,9,7,5,3] [] [] t147928 = true := by
  dsimp only [t147928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181422_ok]
  decide +kernel
def t147927 : CertTree := (.conflictDup 0 3 6 8)
theorem t147927_ok : checkTreeNode 11 72 11 [2,4,10,0,1,0,9,7,5,3] [] [] t147927 = true := by
  decide +kernel
def t147926 : CertTree := (.dual 16 [(1,p 0x992628d34518828c2),(2,p 0x34631458e18c4),(1,p 0xd18c51618c6),(1,p 0x18c6)] [])
theorem t147926_ok : checkTreeNode 11 72 11 [2,4,0,0,1,0,9,7,5,3] [10] [] t147926 = true := by
  decide +kernel
def t147925 : CertTree := (.branch false t181418 [(2,t181419),(3,t181420),(6,t181421)])
theorem t147925_ok : checkTreeNode 11 72 11 [2,4,0,0,1,9,0,7,5,3] [] [] t147925 = true := by
  dsimp only [t147925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181418_ok,t181419_ok,t181420_ok,t181421_ok]
  decide +kernel
def t147924 : CertTree := (.branch false t181414 [(2,t181415),(5,t181416),(6,t181417)])
theorem t147924_ok : checkTreeNode 11 72 11 [2,4,0,9,1,0,0,7,5,3] [] [] t147924 = true := by
  dsimp only [t147924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181414_ok,t181415_ok,t181416_ok,t181417_ok]
  decide +kernel
def t147923 : CertTree := (.conflictDup 5 7 7 10)
theorem t147923_ok : checkTreeNode 11 72 11 [2,4,0,0,1,10,7,9,5,3] [] [] t147923 = true := by
  decide +kernel
def t147922 : CertTree := (.advance 3 5 t181413)
theorem t147922_ok : checkTreeNode 11 72 11 [2,4,0,10,1,0,7,9,5,3] [] [] t147922 = true := by
  dsimp only [t147922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181413_ok]
  decide +kernel
def t147921 : CertTree := (.conflictDup 1 3 7 9)
theorem t147921_ok : checkTreeNode 11 72 11 [2,4,10,0,1,0,7,9,5,3] [] [] t147921 = true := by
  decide +kernel
def t147920 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t147920_ok : checkTreeNode 11 72 11 [2,4,0,0,1,0,7,9,5,3] [10] [] t147920 = true := by
  decide +kernel
def t147919 : CertTree := (.branch false t181409 [(2,t181410),(3,t181411),(7,t181412)])
theorem t147919_ok : checkTreeNode 11 72 11 [2,4,0,0,1,9,7,0,5,3] [] [] t147919 = true := by
  dsimp only [t147919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181409_ok,t181410_ok,t181411_ok,t181412_ok]
  decide +kernel
def t147918 : CertTree := (.branch false t181405 [(2,t181406),(5,t181407),(7,t181408)])
theorem t147918_ok : checkTreeNode 11 72 11 [2,4,0,9,1,0,7,0,5,3] [] [] t147918 = true := by
  dsimp only [t147918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181405_ok,t181406_ok,t181407_ok,t181408_ok]
  decide +kernel
def t147917 : CertTree := (.conflictDup 0 3 7 9)
theorem t147917_ok : checkTreeNode 11 72 11 [2,4,9,0,1,0,7,10,5,3] [] [] t147917 = true := by
  decide +kernel
def t147916 : CertTree := (.advance 4 6 t181404)
theorem t147916_ok : checkTreeNode 11 72 11 [2,4,9,0,1,10,7,0,5,3] [] [] t147916 = true := by
  dsimp only [t147916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181404_ok]
  decide +kernel
def t147915 : CertTree := (.advance 3 5 t181403)
theorem t147915_ok : checkTreeNode 11 72 11 [2,4,9,10,1,0,7,0,5,3] [] [] t147915 = true := by
  dsimp only [t147915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181403_ok]
  decide +kernel
def t147914 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t147914_ok : checkTreeNode 11 72 11 [2,4,9,0,1,0,7,0,5,3] [10] [] t147914 = true := by
  decide +kernel
def t147913 : CertTree := (.advance 1 3 t181402)
theorem t147913_ok : checkTreeNode 11 72 11 [2,4,7,0,1,0,10,9,5,3] [] [] t147913 = true := by
  dsimp only [t147913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181402_ok]
  decide +kernel
def t147912 : CertTree := (.conflictDup 1 3 4 6)
theorem t147912_ok : checkTreeNode 11 72 11 [2,4,7,0,1,10,0,9,5,3] [] [] t147912 = true := by
  decide +kernel
def t147911 : CertTree := (.conflictDup 2 4 7 10)
theorem t147911_ok : checkTreeNode 11 72 11 [2,4,7,10,1,0,0,9,5,3] [] [] t147911 = true := by
  decide +kernel
def t147910 : CertTree := (.dual 16 [(1,p 0x154c931468c41852082902),(2,p 0x133463142908),(1,p 0x3463142908)] [])
theorem t147910_ok : checkTreeNode 11 72 11 [2,4,7,0,1,0,0,9,5,3] [10] [] t147910 = true := by
  decide +kernel
def t147909 : CertTree := (.advance 1 3 t181401)
theorem t147909_ok : checkTreeNode 11 72 11 [2,4,7,0,1,0,9,10,5,3] [] [] t147909 = true := by
  dsimp only [t147909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181401_ok]
  decide +kernel
def t147908 : CertTree := (.conflictDup 1 3 4 6)
theorem t147908_ok : checkTreeNode 11 72 11 [2,4,7,0,1,10,9,0,5,3] [] [] t147908 = true := by
  decide +kernel
def t147907 : CertTree := (.conflictDup 1 3 3 5)
theorem t147907_ok : checkTreeNode 11 72 11 [2,4,7,10,1,0,9,0,5,3] [] [] t147907 = true := by
  decide +kernel
def t147906 : CertTree := (.dual 10001 [(476,p 0x2a520e3c731468a41852082902),(1429,p 0xa92838f1cc5162906)] [])
theorem t147906_ok : checkTreeNode 11 72 11 [2,4,7,0,1,0,9,0,5,3] [10] [] t147906 = true := by
  decide +kernel
def t108850 : CertTree := (.conflictDup 4 6 8 10)
theorem t108850_ok : checkTreeNode 11 72 10 [2,0,0,5,1,9,8,4,7,3] [] [] t108850 = true := by
  decide +kernel
def t108849 : CertTree := (.conflictDup 2 4 7 10)
theorem t108849_ok : checkTreeNode 11 72 10 [2,0,9,5,1,0,8,4,7,3] [] [] t108849 = true := by
  decide +kernel
def t108848 : CertTree := (.conflictDup 0 2 7 9)
theorem t108848_ok : checkTreeNode 11 72 10 [2,9,0,5,1,0,8,4,7,3] [] [] t108848 = true := by
  decide +kernel
def t108847 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t108847_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,8,4,7,3] [9] [] t108847 = true := by
  decide +kernel
def t108846 : CertTree := (.advance 0 2 t148142)
theorem t108846_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,7,4,9,3] [] [] t108846 = true := by
  dsimp only [t108846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148142_ok]
  decide +kernel
def t108845 : CertTree := (.conflictDup 0 2 4 6)
theorem t108845_ok : checkTreeNode 11 72 10 [2,8,0,5,1,9,7,4,0,3] [] [] t108845 = true := by
  decide +kernel
def t108844 : CertTree := (.dual 10002 [(556,p 0xa94940a49c88e62863103186),(555,p 0x54a4a0524e4473143188),(556,p 0x2a52503c73143188)] [])
theorem t108844_ok : checkTreeNode 11 72 10 [2,8,9,5,1,0,7,4,0,3] [] [] t108844 = true := by
  decide +kernel
def t108843 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t108843_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,7,4,0,3] [9] [] t108843 = true := by
  decide +kernel
def t108842 : CertTree := (.conflictDup 3 6 7 9)
theorem t108842_ok : checkTreeNode 11 72 10 [2,0,0,5,1,7,0,4,9,3] [] [] t108842 = true := by
  decide +kernel
def t108841 : CertTree := (.conflictDup 3 6 6 8)
theorem t108841_ok : checkTreeNode 11 72 10 [2,0,0,5,1,7,9,4,0,3] [] [] t108841 = true := by
  decide +kernel
def t108840 : CertTree := (.dual 10000 [(385,p 0x54a4a0a92730939441c81ce31a3082),(384,p 0x2a525054839841ca20e41a3082),(1154,p 0x2a52501ce70a1082)] [])
theorem t108840_ok : checkTreeNode 11 72 10 [2,0,9,5,1,7,0,4,0,3] [] [] t108840 = true := by
  decide +kernel
def t108839 : CertTree := (.branch false t148138 [(2,t148139),(6,t148140),(8,t148141)])
theorem t108839_ok : checkTreeNode 11 72 10 [2,9,0,5,1,7,0,4,0,3] [] [] t108839 = true := by
  dsimp only [t108839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148138_ok,t148139_ok,t148140_ok,t148141_ok]
  decide +kernel
def t108838 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t108838_ok : checkTreeNode 11 72 10 [2,0,0,5,1,7,0,4,0,3] [9] [] t108838 = true := by
  decide +kernel
def t108837 : CertTree := (.branch false t148134 [(2,t148135),(5,t148136),(6,t148137)])
theorem t108837_ok : checkTreeNode 11 72 10 [2,7,0,5,1,0,0,4,8,3] [] [] t108837 = true := by
  dsimp only [t108837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148134_ok,t148135_ok,t148136_ok,t148137_ok]
  decide +kernel
def t108836 : CertTree := (.branch false t148130 [(2,t148131),(5,t148132),(8,t148133)])
theorem t108836_ok : checkTreeNode 11 72 10 [2,7,0,5,1,0,8,4,0,3] [] [] t108836 = true := by
  dsimp only [t108836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148130_ok,t148131_ok,t148132_ok,t148133_ok]
  decide +kernel
def t108835 : CertTree := (.advance 7 9 t148129)
theorem t108835_ok : checkTreeNode 11 72 10 [2,0,5,0,1,7,0,4,6,3] [] [] t108835 = true := by
  dsimp only [t108835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148129_ok]
  decide +kernel
def t108834 : CertTree := (.conflictDup 5 7 7 10)
theorem t108834_ok : checkTreeNode 11 72 10 [2,0,5,0,1,6,9,4,8,3] [] [] t108834 = true := by
  decide +kernel
def t108833 : CertTree := (.conflictDup 2 5 7 10)
theorem t108833_ok : checkTreeNode 11 72 10 [2,0,5,9,1,6,0,4,8,3] [] [] t108833 = true := by
  decide +kernel
def t108832 : CertTree := (.conflictDup 0 2 8 10)
theorem t108832_ok : checkTreeNode 11 72 10 [2,9,5,0,1,6,0,4,8,3] [] [] t108832 = true := by
  decide +kernel
def t108831 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108831_ok : checkTreeNode 11 72 10 [2,0,5,0,1,6,0,4,8,3] [9] [] t108831 = true := by
  decide +kernel
def t108830 : CertTree := (.conflictDup 1 3 7 9)
theorem t108830_ok : checkTreeNode 11 72 10 [2,8,5,0,1,6,0,4,9,3] [] [] t108830 = true := by
  decide +kernel
def t108829 : CertTree := (.conflictDup 1 3 6 8)
theorem t108829_ok : checkTreeNode 11 72 10 [2,8,5,0,1,6,9,4,0,3] [] [] t108829 = true := by
  decide +kernel
def t108828 : CertTree := (.conflictDup 0 2 3 5)
theorem t108828_ok : checkTreeNode 11 72 10 [2,8,5,9,1,6,0,4,0,3] [] [] t108828 = true := by
  decide +kernel
def t108827 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108827_ok : checkTreeNode 11 72 10 [2,8,5,0,1,6,0,4,0,3] [9] [] t108827 = true := by
  decide +kernel
def t108826 : CertTree := (.conflictDup 5 7 7 10)
theorem t108826_ok : checkTreeNode 11 72 10 [2,5,0,0,1,9,6,4,8,3] [] [] t108826 = true := by
  decide +kernel
def t108825 : CertTree := (.conflictDup 3 5 6 8)
theorem t108825_ok : checkTreeNode 11 72 10 [2,5,0,9,1,0,6,4,8,3] [] [] t108825 = true := by
  decide +kernel
def t108824 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t108824_ok : checkTreeNode 11 72 10 [2,5,9,0,1,0,6,4,8,3] [] [] t108824 = true := by
  decide +kernel
def t108823 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108823_ok : checkTreeNode 11 72 10 [2,5,0,0,1,0,6,4,8,3] [9] [] t108823 = true := by
  decide +kernel
def t108822 : CertTree := (.advance 6 8 t148128)
theorem t108822_ok : checkTreeNode 11 72 10 [2,5,0,8,1,0,6,4,0,3] [] [] t108822 = true := by
  dsimp only [t108822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148128_ok]
  decide +kernel
def t108821 : CertTree := (.conflictDup 1 3 7 9)
theorem t108821_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,6,4,9,3] [] [] t108821 = true := by
  decide +kernel
def t108820 : CertTree := (.conflictDup 4 6 6 8)
theorem t108820_ok : checkTreeNode 11 72 10 [2,5,8,0,1,9,6,4,0,3] [] [] t108820 = true := by
  decide +kernel
def t108819 : CertTree := (.conflictDup 3 5 6 8)
theorem t108819_ok : checkTreeNode 11 72 10 [2,5,8,9,1,0,6,4,0,3] [] [] t108819 = true := by
  decide +kernel
def t108818 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108818_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,6,4,0,3] [9] [] t108818 = true := by
  decide +kernel
def t108817 : CertTree := (.conflictDup 6 8 8 10)
theorem t108817_ok : checkTreeNode 11 72 10 [2,5,6,0,1,0,8,4,9,3] [] [] t108817 = true := by
  decide +kernel
def t108816 : CertTree := (.advance 4 6 t148127)
theorem t108816_ok : checkTreeNode 11 72 10 [2,5,6,0,1,9,8,4,0,3] [] [] t108816 = true := by
  dsimp only [t108816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148127_ok]
  decide +kernel
def t108815 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t108815_ok : checkTreeNode 11 72 10 [2,5,6,9,1,0,8,4,0,3] [] [] t108815 = true := by
  decide +kernel
def t108814 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108814_ok : checkTreeNode 11 72 10 [2,5,6,0,1,0,8,4,0,3] [9] [] t108814 = true := by
  decide +kernel
def t108813 : CertTree := (.branch false t148123 [(3,t148124),(6,t148125),(8,t148126)])
theorem t108813_ok : checkTreeNode 11 72 10 [2,5,6,0,1,8,0,4,0,3] [] [] t108813 = true := by
  dsimp only [t108813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148123_ok,t148124_ok,t148125_ok,t148126_ok]
  decide +kernel
def t108624 : CertTree := (.branch false t147926 [(2,t147927),(3,t147928),(5,t147929)])
theorem t108624_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,9,7,5,3] [] [] t108624 = true := by
  dsimp only [t108624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147926_ok,t147927_ok,t147928_ok,t147929_ok]
  decide +kernel
def t108623 : CertTree := (.advance 4 6 t147925)
theorem t108623_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,0,7,5,3] [] [] t108623 = true := by
  dsimp only [t108623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147925_ok]
  decide +kernel
def t108622 : CertTree := (.advance 3 5 t147924)
theorem t108622_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,0,7,5,3] [] [] t108622 = true := by
  dsimp only [t108622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147924_ok]
  decide +kernel
def t108621 : CertTree := (.conflictDup 0 3 7 10)
theorem t108621_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,0,7,5,3] [] [] t108621 = true := by
  decide +kernel
def t108620 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t108620_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,0,7,5,3] [9] [] t108620 = true := by
  decide +kernel
def t108619 : CertTree := (.branch false t147920 [(2,t147921),(3,t147922),(5,t147923)])
theorem t108619_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,7,9,5,3] [] [] t108619 = true := by
  dsimp only [t108619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147920_ok,t147921_ok,t147922_ok,t147923_ok]
  decide +kernel
def t108618 : CertTree := (.advance 4 6 t147919)
theorem t108618_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,7,0,5,3] [] [] t108618 = true := by
  dsimp only [t108618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147919_ok]
  decide +kernel
def t108617 : CertTree := (.advance 3 5 t147918)
theorem t108617_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,7,0,5,3] [] [] t108617 = true := by
  dsimp only [t108617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147918_ok]
  decide +kernel
def t108616 : CertTree := (.branch false t147914 [(3,t147915),(5,t147916),(7,t147917)])
theorem t108616_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,7,0,5,3] [] [] t108616 = true := by
  dsimp only [t108616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147914_ok,t147915_ok,t147916_ok,t147917_ok]
  decide +kernel
def t108615 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t108615_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,7,0,5,3] [9] [] t108615 = true := by
  decide +kernel
def t108614 : CertTree := (.branch false t147910 [(3,t147911),(5,t147912),(6,t147913)])
theorem t108614_ok : checkTreeNode 11 72 10 [2,4,7,0,1,0,0,9,5,3] [] [] t108614 = true := by
  dsimp only [t108614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147910_ok,t147911_ok,t147912_ok,t147913_ok]
  decide +kernel
def t108613 : CertTree := (.branch false t147906 [(3,t147907),(5,t147908),(7,t147909)])
theorem t108613_ok : checkTreeNode 11 72 10 [2,4,7,0,1,0,9,0,5,3] [] [] t108613 = true := by
  dsimp only [t108613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147906_ok,t147907_ok,t147908_ok,t147909_ok]
  decide +kernel
def t108612 : CertTree := (.dual 2 [(1,p 0x44739c2908),(1,p 0x2239ce)] [])
theorem t108612_ok : checkTreeNode 11 72 10 [2,4,7,0,1,9,0,0,5,3] [] [] t108612 = true := by
  decide +kernel
def t108611 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108611_ok : checkTreeNode 11 72 10 [2,4,7,9,1,0,0,0,5,3] [] [] t108611 = true := by
  decide +kernel
def t108610 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t108610_ok : checkTreeNode 11 72 10 [2,4,7,0,1,0,0,0,5,3] [9] [] t108610 = true := by
  decide +kernel
def t69337 : CertTree := (.branch false t108847 [(1,t108848),(2,t108849),(5,t108850)])
theorem t69337_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,8,4,7,3] [] [] t69337 = true := by
  dsimp only [t69337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108847_ok,t108848_ok,t108849_ok,t108850_ok]
  decide +kernel
def t69336 : CertTree := (.conflictDup 3 6 7 10)
theorem t69336_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,0,4,7,3] [] [] t69336 = true := by
  decide +kernel
def t69335 : CertTree := (.conflictDup 2 5 7 10)
theorem t69335_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,0,4,7,3] [] [] t69335 = true := by
  decide +kernel
def t69334 : CertTree := (.conflictDup 0 2 8 10)
theorem t69334_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,0,4,7,3] [] [] t69334 = true := by
  decide +kernel
def t69333 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t69333_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,0,4,7,3] [8] [] t69333 = true := by
  decide +kernel
def t69332 : CertTree := (.conflictDup 6 8 8 10)
theorem t69332_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,7,4,8,3] [] [] t69332 = true := by
  decide +kernel
def t69331 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t69331_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,7,4,0,3] [] [] t69331 = true := by
  decide +kernel
def t69330 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x29290a1082)] [])
theorem t69330_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,7,4,0,3] [] [] t69330 = true := by
  decide +kernel
def t69329 : CertTree := (.branch false t108843 [(2,t108844),(5,t108845),(8,t108846)])
theorem t69329_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,7,4,0,3] [] [] t69329 = true := by
  dsimp only [t69329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108843_ok,t108844_ok,t108845_ok,t108846_ok]
  decide +kernel
def t69328 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t69328_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,7,4,0,3] [8] [] t69328 = true := by
  decide +kernel
def t69327 : CertTree := (.branch false t108838 [(1,t108839),(2,t108840),(6,t108841),(8,t108842)])
theorem t69327_ok : checkTreeNode 11 72 9 [2,0,0,5,1,7,0,4,0,3] [] [] t69327 = true := by
  dsimp only [t69327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108838_ok,t108839_ok,t108840_ok,t108841_ok,t108842_ok]
  decide +kernel
def t69326 : CertTree := (.advance 0 2 t108837)
theorem t69326_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,0,4,8,3] [] [] t69326 = true := by
  dsimp only [t69326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108837_ok]
  decide +kernel
def t69325 : CertTree := (.advance 0 2 t108836)
theorem t69325_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,8,4,0,3] [] [] t69325 = true := by
  dsimp only [t69325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108836_ok]
  decide +kernel
def t69324 : CertTree := (.conflictDup 0 2 4 6)
theorem t69324_ok : checkTreeNode 11 72 9 [2,7,0,5,1,8,0,4,0,3] [] [] t69324 = true := by
  decide +kernel
def t69323 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t69323_ok : checkTreeNode 11 72 9 [2,7,8,5,1,0,0,4,0,3] [] [] t69323 = true := by
  decide +kernel
def t69322 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t69322_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,0,4,0,3] [8] [] t69322 = true := by
  decide +kernel
def t69321 : CertTree := (.advance 8 10 t108835)
theorem t69321_ok : checkTreeNode 11 72 9 [2,0,5,0,1,7,0,4,6,3] [] [] t69321 = true := by
  dsimp only [t69321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108835_ok]
  decide +kernel
def t69320 : CertTree := (.conflictDup 1 3 7 9)
theorem t69320_ok : checkTreeNode 11 72 9 [2,7,5,0,1,0,6,4,8,3] [] [] t69320 = true := by
  decide +kernel
def t69319 : CertTree := (.conflictDup 0 3 5 7)
theorem t69319_ok : checkTreeNode 11 72 9 [2,7,5,0,1,8,6,4,0,3] [] [] t69319 = true := by
  decide +kernel
def t69318 : CertTree := (.conflictDup 0 2 3 5)
theorem t69318_ok : checkTreeNode 11 72 9 [2,7,5,8,1,0,6,4,0,3] [] [] t69318 = true := by
  decide +kernel
def t69317 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t69317_ok : checkTreeNode 11 72 9 [2,7,5,0,1,0,6,4,0,3] [8] [] t69317 = true := by
  decide +kernel
def t69316 : CertTree := (.branch false t108831 [(1,t108832),(3,t108833),(6,t108834)])
theorem t69316_ok : checkTreeNode 11 72 9 [2,0,5,0,1,6,0,4,8,3] [] [] t69316 = true := by
  dsimp only [t69316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108831_ok,t108832_ok,t108833_ok,t108834_ok]
  decide +kernel
def t69315 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69315_ok : checkTreeNode 11 72 9 [2,0,5,0,1,6,8,4,0,3] [] [] t69315 = true := by
  decide +kernel
def t69314 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t69314_ok : checkTreeNode 11 72 9 [2,0,5,8,1,6,0,4,0,3] [] [] t69314 = true := by
  decide +kernel
def t69313 : CertTree := (.branch false t108827 [(3,t108828),(6,t108829),(8,t108830)])
theorem t69313_ok : checkTreeNode 11 72 9 [2,8,5,0,1,6,0,4,0,3] [] [] t69313 = true := by
  dsimp only [t69313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108827_ok,t108828_ok,t108829_ok,t108830_ok]
  decide +kernel
def t69312 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69312_ok : checkTreeNode 11 72 9 [2,0,5,0,1,6,0,4,0,3] [8] [] t69312 = true := by
  decide +kernel
def t69311 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t69311_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,8,4,6,3] [] [] t69311 = true := by
  decide +kernel
def t69310 : CertTree := (.conflictDup 4 6 8 10)
theorem t69310_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,0,4,6,3] [] [] t69310 = true := by
  decide +kernel
def t69309 : CertTree := (.conflictDup 3 5 8 10)
theorem t69309_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,0,4,6,3] [] [] t69309 = true := by
  decide +kernel
def t69308 : CertTree := (.conflictDup 1 3 7 10)
theorem t69308_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,0,4,6,3] [] [] t69308 = true := by
  decide +kernel
def t69307 : CertTree := (.dual 16 [(1,p 0x2a992628d34518828c2),(2,p 0x1334631458e18c4),(1,p 0xd18c51618c6),(1,p 0x18c6)] [])
theorem t69307_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,0,4,6,3] [8] [] t69307 = true := by
  decide +kernel
def t69306 : CertTree := (.branch false t108823 [(2,t108824),(3,t108825),(5,t108826)])
theorem t69306_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,6,4,8,3] [] [] t69306 = true := by
  dsimp only [t69306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108823_ok,t108824_ok,t108825_ok,t108826_ok]
  decide +kernel
def t69305 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t69305_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,6,4,0,3] [] [] t69305 = true := by
  decide +kernel
def t69304 : CertTree := (.advance 3 5 t108822)
theorem t69304_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,6,4,0,3] [] [] t69304 = true := by
  dsimp only [t69304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108822_ok]
  decide +kernel
def t69303 : CertTree := (.branch false t108818 [(3,t108819),(5,t108820),(8,t108821)])
theorem t69303_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,6,4,0,3] [] [] t69303 = true := by
  dsimp only [t69303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108818_ok,t108819_ok,t108820_ok,t108821_ok]
  decide +kernel
def t69302 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69302_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,6,4,0,3] [8] [] t69302 = true := by
  decide +kernel
def t69301 : CertTree := (.conflictDup 1 3 8 10)
theorem t69301_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,0,4,8,3] [] [] t69301 = true := by
  decide +kernel
def t69300 : CertTree := (.branch false t108814 [(3,t108815),(5,t108816),(8,t108817)])
theorem t69300_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,8,4,0,3] [] [] t69300 = true := by
  dsimp only [t69300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108814_ok,t108815_ok,t108816_ok,t108817_ok]
  decide +kernel
def t69299 : CertTree := (.advance 4 6 t108813)
theorem t69299_ok : checkTreeNode 11 72 9 [2,5,6,0,1,8,0,4,0,3] [] [] t69299 = true := by
  dsimp only [t69299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108813_ok]
  decide +kernel
def t69298 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t69298_ok : checkTreeNode 11 72 9 [2,5,6,8,1,0,0,4,0,3] [] [] t69298 = true := by
  decide +kernel
def t69297 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69297_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,0,4,0,3] [8] [] t69297 = true := by
  decide +kernel
def t69114 : CertTree := (.branch false t108620 [(2,t108621),(3,t108622),(5,t108623),(6,t108624)])
theorem t69114_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,0,7,5,3] [] [] t69114 = true := by
  dsimp only [t69114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108620_ok,t108621_ok,t108622_ok,t108623_ok,t108624_ok]
  decide +kernel
def t69113 : CertTree := (.branch false t108615 [(2,t108616),(3,t108617),(5,t108618),(7,t108619)])
theorem t69113_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,7,0,5,3] [] [] t69113 = true := by
  dsimp only [t69113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108615_ok,t108616_ok,t108617_ok,t108618_ok,t108619_ok]
  decide +kernel
def t69112 : CertTree := (.branch false t108610 [(3,t108611),(5,t108612),(6,t108613),(7,t108614)])
theorem t69112_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,0,0,5,3] [] [] t69112 = true := by
  dsimp only [t69112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108610_ok,t108611_ok,t108612_ok,t108613_ok,t108614_ok]
  decide +kernel
def t37564 : CertTree := (.branch false t69333 [(1,t69334),(2,t69335),(5,t69336),(6,t69337)])
theorem t37564_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,0,4,7,3] [] [] t37564 = true := by
  dsimp only [t37564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69333_ok,t69334_ok,t69335_ok,t69336_ok,t69337_ok]
  decide +kernel
def t37563 : CertTree := (.branch false t69328 [(1,t69329),(2,t69330),(5,t69331),(8,t69332)])
theorem t37563_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,7,4,0,3] [] [] t37563 = true := by
  dsimp only [t37563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69328_ok,t69329_ok,t69330_ok,t69331_ok,t69332_ok]
  decide +kernel
def t37562 : CertTree := (.advance 4 6 t69327)
theorem t37562_ok : checkTreeNode 11 72 8 [2,0,0,5,1,7,0,4,0,3] [] [] t37562 = true := by
  dsimp only [t37562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69327_ok]
  decide +kernel
def t37561 : CertTree := (.dual 10000 [(833,p 0xa949415448314398818c3162882),(417,p 0xa9494153c7314318818c3162882)] [])
theorem t37561_ok : checkTreeNode 11 72 8 [2,0,7,5,1,0,0,4,0,3] [] [] t37561 = true := by
  decide +kernel
def t37560 : CertTree := (.branch false t69322 [(2,t69323),(5,t69324),(6,t69325),(8,t69326)])
theorem t37560_ok : checkTreeNode 11 72 8 [2,7,0,5,1,0,0,4,0,3] [] [] t37560 = true := by
  dsimp only [t37560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69322_ok,t69323_ok,t69324_ok,t69325_ok,t69326_ok]
  decide +kernel
def t37559 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t37559_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,0,4,0,3] [7] [] t37559 = true := by
  decide +kernel
def t37558 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37558_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,7,4,6,3] [] [] t37558 = true := by
  decide +kernel
def t37557 : CertTree := (.advance 4 6 t69321)
theorem t37557_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,0,4,6,3] [] [] t37557 = true := by
  dsimp only [t37557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69321_ok]
  decide +kernel
def t37556 : CertTree := (.conflictDup 2 5 7 10)
theorem t37556_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,0,4,6,3] [] [] t37556 = true := by
  decide +kernel
def t37555 : CertTree := (.conflictDup 0 2 8 10)
theorem t37555_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,0,4,6,3] [] [] t37555 = true := by
  decide +kernel
def t37554 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37554_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,0,4,6,3] [7] [] t37554 = true := by
  decide +kernel
def t37553 : CertTree := (.conflictDup 6 8 8 10)
theorem t37553_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,6,4,7,3] [] [] t37553 = true := by
  decide +kernel
def t37552 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t37552_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,6,4,0,3] [] [] t37552 = true := by
  decide +kernel
def t37551 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x1529280a1082),(1111,p 0x4a52)] [])
theorem t37551_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,6,4,0,3] [] [] t37551 = true := by
  decide +kernel
def t37550 : CertTree := (.branch false t69317 [(3,t69318),(5,t69319),(8,t69320)])
theorem t37550_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,6,4,0,3] [] [] t37550 = true := by
  dsimp only [t37550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69317_ok,t69318_ok,t69319_ok,t69320_ok]
  decide +kernel
def t37549 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37549_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,6,4,0,3] [7] [] t37549 = true := by
  decide +kernel
def t37548 : CertTree := (.branch false t69312 [(1,t69313),(3,t69314),(6,t69315),(8,t69316)])
theorem t37548_ok : checkTreeNode 11 72 8 [2,0,5,0,1,6,0,4,0,3] [] [] t37548 = true := by
  dsimp only [t37548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69312_ok,t69313_ok,t69314_ok,t69315_ok,t69316_ok]
  decide +kernel
def t37547 : CertTree := (.conflictDup 1 3 7 9)
theorem t37547_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,0,4,7,3] [] [] t37547 = true := by
  decide +kernel
def t37546 : CertTree := (.conflictDup 1 3 6 8)
theorem t37546_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,7,4,0,3] [] [] t37546 = true := by
  decide +kernel
def t37545 : CertTree := (.conflictDup 0 2 4 6)
theorem t37545_ok : checkTreeNode 11 72 8 [2,6,5,0,1,7,0,4,0,3] [] [] t37545 = true := by
  decide +kernel
def t37544 : CertTree := (.conflictDup 0 2 3 5)
theorem t37544_ok : checkTreeNode 11 72 8 [2,6,5,7,1,0,0,4,0,3] [] [] t37544 = true := by
  decide +kernel
def t37543 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37543_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,0,4,0,3] [7] [] t37543 = true := by
  decide +kernel
def t37542 : CertTree := (.branch false t69307 [(2,t69308),(3,t69309),(5,t69310),(6,t69311)])
theorem t37542_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,0,4,6,3] [] [] t37542 = true := by
  dsimp only [t37542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69307_ok,t69308_ok,t69309_ok,t69310_ok,t69311_ok]
  decide +kernel
def t37541 : CertTree := (.branch false t69302 [(2,t69303),(3,t69304),(5,t69305),(8,t69306)])
theorem t37541_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,6,4,0,3] [] [] t37541 = true := by
  dsimp only [t37541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69302_ok,t69303_ok,t69304_ok,t69305_ok,t69306_ok]
  decide +kernel
def t37540 : CertTree := (.branch false t69297 [(3,t69298),(5,t69299),(6,t69300),(8,t69301)])
theorem t37540_ok : checkTreeNode 11 72 8 [2,5,6,0,1,0,0,4,0,3] [] [] t37540 = true := by
  dsimp only [t37540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69297_ok,t69298_ok,t69299_ok,t69300_ok,t69301_ok]
  decide +kernel
def t37399 : CertTree := (.advance 8 10 t69114)
theorem t37399_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,7,5,3] [] [] t37399 = true := by
  dsimp only [t37399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69114_ok]
  decide +kernel
def t37398 : CertTree := (.advance 8 10 t69113)
theorem t37398_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,7,0,5,3] [] [] t37398 = true := by
  dsimp only [t37398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69113_ok]
  decide +kernel
def t37397 : CertTree := (.conflictDup 4 6 8 10)
theorem t37397_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,0,0,5,3] [] [] t37397 = true := by
  decide +kernel
def t37396 : CertTree := (.conflictDup 3 5 8 10)
theorem t37396_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,0,0,5,3] [] [] t37396 = true := by
  decide +kernel
def t37395 : CertTree := (.advance 8 10 t69112)
theorem t37395_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,0,0,5,3] [] [] t37395 = true := by
  dsimp only [t37395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69112_ok]
  decide +kernel
def t37394 : CertTree := (.dual 11 [(1,p 0xaaa88e628d2c418820c2),(1,p 0xa9e78c628b1c318818c2),(1,p 0x113cd18c51618c6)] [])
theorem t37394_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,0,0,5,3] [7] [] t37394 = true := by
  decide +kernel
def t17607 : CertTree := (.branch false t37559 [(1,t37560),(2,t37561),(5,t37562),(6,t37563),(8,t37564)])
theorem t17607_ok : checkTreeNode 11 72 7 [2,0,0,5,1,0,0,4,0,3] [] [] t17607 = true := by
  dsimp only [t17607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37559_ok,t37560_ok,t37561_ok,t37562_ok,t37563_ok,t37564_ok]
  decide +kernel
def t17606 : CertTree := (.branch false t37554 [(1,t37555),(3,t37556),(5,t37557),(6,t37558)])
theorem t17606_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,4,6,3] [] [] t17606 = true := by
  dsimp only [t17606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37554_ok,t37555_ok,t37556_ok,t37557_ok,t37558_ok]
  decide +kernel
def t17605 : CertTree := (.branch false t37549 [(1,t37550),(3,t37551),(5,t37552),(8,t37553)])
theorem t17605_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,6,4,0,3] [] [] t17605 = true := by
  dsimp only [t17605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37549_ok,t37550_ok,t37551_ok,t37552_ok,t37553_ok]
  decide +kernel
def t17604 : CertTree := (.advance 4 6 t37548)
theorem t17604_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,0,4,0,3] [] [] t17604 = true := by
  dsimp only [t17604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37548_ok]
  decide +kernel
def t17603 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t17603_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,0,4,0,3] [] [] t17603 = true := by
  decide +kernel
def t17602 : CertTree := (.branch false t37543 [(3,t37544),(5,t37545),(6,t37546),(8,t37547)])
theorem t17602_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,0,4,0,3] [] [] t17602 = true := by
  dsimp only [t17602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37543_ok,t37544_ok,t37545_ok,t37546_ok,t37547_ok]
  decide +kernel
def t17601 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17601_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,4,0,3] [6] [] t17601 = true := by
  decide +kernel
def t17600 : CertTree := (.advance 0 2 t37542)
theorem t17600_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,0,4,6,3] [] [] t17600 = true := by
  dsimp only [t17600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37542_ok]
  decide +kernel
def t17599 : CertTree := (.advance 0 2 t37541)
theorem t17599_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,6,4,0,3] [] [] t17599 = true := by
  dsimp only [t17599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37541_ok]
  decide +kernel
def t17598 : CertTree := (.conflictDup 0 2 4 6)
theorem t17598_ok : checkTreeNode 11 72 7 [2,5,0,0,1,6,0,4,0,3] [] [] t17598 = true := by
  decide +kernel
def t17597 : CertTree := (.conflictDup 0 2 3 5)
theorem t17597_ok : checkTreeNode 11 72 7 [2,5,0,6,1,0,0,4,0,3] [] [] t17597 = true := by
  decide +kernel
def t17596 : CertTree := (.advance 0 2 t37540)
theorem t17596_ok : checkTreeNode 11 72 7 [2,5,6,0,1,0,0,4,0,3] [] [] t17596 = true := by
  dsimp only [t17596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37540_ok]
  decide +kernel
def t17595 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t17595_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,0,4,0,3] [6] [] t17595 = true := by
  decide +kernel
def t17530 : CertTree := (.branch false t37394 [(2,t37395),(3,t37396),(5,t37397),(6,t37398),(7,t37399)])
theorem t17530_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,0,0,5,3] [] [] t17530 = true := by
  dsimp only [t17530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37394_ok,t37395_ok,t37396_ok,t37397_ok,t37398_ok,t37399_ok]
  decide +kernel
def t6243 : CertTree := (.advance 3 5 t17607)
theorem t6243_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,0,4,0,3] [] [] t6243 = true := by
  dsimp only [t6243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17607_ok]
  decide +kernel
def t6242 : CertTree := (.branch false t17601 [(1,t17602),(3,t17603),(5,t17604),(6,t17605),(8,t17606)])
theorem t6242_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,0,4,0,3] [] [] t6242 = true := by
  dsimp only [t6242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17601_ok,t17602_ok,t17603_ok,t17604_ok,t17605_ok,t17606_ok]
  decide +kernel
def t6241 : CertTree := (.branch false t17595 [(2,t17596),(3,t17597),(5,t17598),(6,t17599),(8,t17600)])
theorem t6241_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,0,4,0,3] [] [] t6241 = true := by
  dsimp only [t6241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17595_ok,t17596_ok,t17597_ok,t17598_ok,t17599_ok,t17600_ok]
  decide +kernel
def t6240 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6240_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,4,0,3] [5] [] t6240 = true := by
  decide +kernel
def t6223 : CertTree := (.advance 0 2 t17530)
theorem t6223_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,0,0,5,3] [] [] t6223 = true := by
  dsimp only [t6223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17530_ok]
  decide +kernel
end Pure11L72
