import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225439 : CertTree := (.conflictDup 2 5 7 10)
theorem t225439_ok : checkTreeNode 11 72 15 [2,6,14,4,1,12,11,9,7,3] [] [] t225439 = true := by
  decide +kernel
def t225438 : CertTree := (.dual 11 [(1,p 0x3c518828c2)] [])
theorem t225438_ok : checkTreeNode 11 72 15 [2,6,0,4,1,12,11,9,7,3] [14] [] t225438 = true := by
  decide +kernel
def t225437 : CertTree := (.conflictDup 2 5 7 10)
theorem t225437_ok : checkTreeNode 11 72 15 [2,6,14,4,1,10,13,7,9,3] [] [] t225437 = true := by
  decide +kernel
def t225436 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225436_ok : checkTreeNode 11 72 15 [2,6,0,4,1,10,13,7,9,3] [14] [] t225436 = true := by
  decide +kernel
def t219485 : CertTree := (.conflictDup 4 7 7 9)
theorem t219485_ok : checkTreeNode 11 72 14 [2,8,0,4,1,11,7,13,6,3] [] [] t219485 = true := by
  decide +kernel
def t219484 : CertTree := (.conflictDup 2 5 5 7)
theorem t219484_ok : checkTreeNode 11 72 14 [2,8,13,4,1,11,7,0,6,3] [] [] t219484 = true := by
  decide +kernel
def t219483 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219483_ok : checkTreeNode 11 72 14 [2,8,0,4,1,11,7,0,6,3] [13] [] t219483 = true := by
  decide +kernel
def t219482 : CertTree := (.branch false t225438 [(2,t225439)])
theorem t219482_ok : checkTreeNode 11 72 14 [2,6,0,4,1,12,11,9,7,3] [] [] t219482 = true := by
  dsimp only [t219482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225438_ok,t225439_ok]
  decide +kernel
def t219481 : CertTree := (.conflictDup 5 7 7 9)
theorem t219481_ok : checkTreeNode 11 72 14 [2,6,0,4,1,11,9,13,7,3] [] [] t219481 = true := by
  decide +kernel
def t219480 : CertTree := (.conflictDup 0 3 4 7)
theorem t219480_ok : checkTreeNode 11 72 14 [2,6,13,4,1,11,9,0,7,3] [] [] t219480 = true := by
  decide +kernel
def t219479 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219479_ok : checkTreeNode 11 72 14 [2,6,0,4,1,11,9,0,7,3] [13] [] t219479 = true := by
  decide +kernel
def t219478 : CertTree := (.branch false t225436 [(2,t225437)])
theorem t219478_ok : checkTreeNode 11 72 14 [2,6,0,4,1,10,13,7,9,3] [] [] t219478 = true := by
  dsimp only [t219478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225436_ok,t225437_ok]
  decide +kernel
def t219477 : CertTree := (.conflictDup 1 3 7 10)
theorem t219477_ok : checkTreeNode 11 72 14 [2,6,13,4,1,10,0,7,9,3] [] [] t219477 = true := by
  decide +kernel
def t219476 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t219476_ok : checkTreeNode 11 72 14 [2,6,0,4,1,10,0,7,9,3] [13] [] t219476 = true := by
  decide +kernel
def t219475 : CertTree := (.conflictDup 3 7 7 9)
theorem t219475_ok : checkTreeNode 11 72 14 [2,6,0,4,1,10,7,13,9,3] [] [] t219475 = true := by
  decide +kernel
def t219474 : CertTree := (.conflictDup 2 4 5 7)
theorem t219474_ok : checkTreeNode 11 72 14 [2,6,13,4,1,10,7,0,9,3] [] [] t219474 = true := by
  decide +kernel
def t219473 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219473_ok : checkTreeNode 11 72 14 [2,6,0,4,1,10,7,0,9,3] [13] [] t219473 = true := by
  decide +kernel
def t206243 : CertTree := (.conflictDup 4 6 7 9)
theorem t206243_ok : checkTreeNode 11 72 13 [2,8,0,4,1,12,11,7,6,3] [] [] t206243 = true := by
  decide +kernel
def t206242 : CertTree := (.conflictDup 2 4 7 10)
theorem t206242_ok : checkTreeNode 11 72 13 [2,8,12,4,1,0,11,7,6,3] [] [] t206242 = true := by
  decide +kernel
def t206241 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206241_ok : checkTreeNode 11 72 13 [2,8,0,4,1,0,11,7,6,3] [12] [] t206241 = true := by
  decide +kernel
def t206240 : CertTree := (.conflictDup 4 7 7 10)
theorem t206240_ok : checkTreeNode 11 72 13 [2,8,0,4,1,12,7,11,6,3] [] [] t206240 = true := by
  decide +kernel
def t206239 : CertTree := (.conflictDup 1 3 7 10)
theorem t206239_ok : checkTreeNode 11 72 13 [2,8,12,4,1,0,7,11,6,3] [] [] t206239 = true := by
  decide +kernel
def t206238 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206238_ok : checkTreeNode 11 72 13 [2,8,0,4,1,0,7,11,6,3] [12] [] t206238 = true := by
  decide +kernel
def t206237 : CertTree := (.branch false t219483 [(2,t219484),(7,t219485)])
theorem t206237_ok : checkTreeNode 11 72 13 [2,8,0,4,1,11,7,0,6,3] [] [] t206237 = true := by
  dsimp only [t206237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219483_ok,t219484_ok,t219485_ok]
  decide +kernel
def t206236 : CertTree := (.conflictDup 4 6 7 9)
theorem t206236_ok : checkTreeNode 11 72 13 [2,9,0,4,1,12,8,6,7,3] [] [] t206236 = true := by
  decide +kernel
def t206235 : CertTree := (.conflictDup 2 4 7 10)
theorem t206235_ok : checkTreeNode 11 72 13 [2,9,12,4,1,0,8,6,7,3] [] [] t206235 = true := by
  decide +kernel
def t206234 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t206234_ok : checkTreeNode 11 72 13 [2,9,0,4,1,0,8,6,7,3] [12] [] t206234 = true := by
  decide +kernel
def t206233 : CertTree := (.conflictDup 3 6 7 10)
theorem t206233_ok : checkTreeNode 11 72 13 [2,7,0,4,1,12,10,6,8,3] [] [] t206233 = true := by
  decide +kernel
def t206232 : CertTree := (.conflictDup 2 5 7 10)
theorem t206232_ok : checkTreeNode 11 72 13 [2,7,12,4,1,0,10,6,8,3] [] [] t206232 = true := by
  decide +kernel
def t206231 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206231_ok : checkTreeNode 11 72 13 [2,7,0,4,1,0,10,6,8,3] [12] [] t206231 = true := by
  decide +kernel
def t206230 : CertTree := (.conflictDup 5 7 7 10)
theorem t206230_ok : checkTreeNode 11 72 13 [2,9,0,4,1,12,6,8,7,3] [] [] t206230 = true := by
  decide +kernel
def t206229 : CertTree := (.conflictDup 1 3 6 9)
theorem t206229_ok : checkTreeNode 11 72 13 [2,9,12,4,1,0,6,8,7,3] [] [] t206229 = true := by
  decide +kernel
def t206228 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t206228_ok : checkTreeNode 11 72 13 [2,9,0,4,1,0,6,8,7,3] [12] [] t206228 = true := by
  decide +kernel
def t206227 : CertTree := (.conflictDup 5 7 7 9)
theorem t206227_ok : checkTreeNode 11 72 13 [2,7,0,4,1,12,6,10,8,3] [] [] t206227 = true := by
  decide +kernel
def t206226 : CertTree := (.conflictDup 0 3 7 10)
theorem t206226_ok : checkTreeNode 11 72 13 [2,7,12,4,1,0,6,10,8,3] [] [] t206226 = true := by
  decide +kernel
def t206225 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206225_ok : checkTreeNode 11 72 13 [2,7,0,4,1,0,6,10,8,3] [12] [] t206225 = true := by
  decide +kernel
def t206224 : CertTree := (.advance 4 6 t219482)
theorem t206224_ok : checkTreeNode 11 72 13 [2,6,0,4,1,12,11,9,7,3] [] [] t206224 = true := by
  dsimp only [t206224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219482_ok]
  decide +kernel
def t206223 : CertTree := (.conflictDup 2 4 7 9)
theorem t206223_ok : checkTreeNode 11 72 13 [2,6,12,4,1,0,11,9,7,3] [] [] t206223 = true := by
  decide +kernel
def t206222 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206222_ok : checkTreeNode 11 72 13 [2,6,0,4,1,0,11,9,7,3] [12] [] t206222 = true := by
  decide +kernel
def t206221 : CertTree := (.conflictDup 5 7 7 10)
theorem t206221_ok : checkTreeNode 11 72 13 [2,6,0,4,1,12,9,11,7,3] [] [] t206221 = true := by
  decide +kernel
def t206220 : CertTree := (.conflictDup 1 3 7 9)
theorem t206220_ok : checkTreeNode 11 72 13 [2,6,12,4,1,0,9,11,7,3] [] [] t206220 = true := by
  decide +kernel
def t206219 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206219_ok : checkTreeNode 11 72 13 [2,6,0,4,1,0,9,11,7,3] [12] [] t206219 = true := by
  decide +kernel
def t206218 : CertTree := (.branch false t219479 [(2,t219480),(7,t219481)])
theorem t206218_ok : checkTreeNode 11 72 13 [2,6,0,4,1,11,9,0,7,3] [] [] t206218 = true := by
  dsimp only [t206218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219479_ok,t219480_ok,t219481_ok]
  decide +kernel
def t206217 : CertTree := (.branch false t219476 [(2,t219477),(6,t219478)])
theorem t206217_ok : checkTreeNode 11 72 13 [2,6,0,4,1,10,0,7,9,3] [] [] t206217 = true := by
  dsimp only [t206217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219476_ok,t219477_ok,t219478_ok]
  decide +kernel
def t206216 : CertTree := (.branch false t219473 [(2,t219474),(7,t219475)])
theorem t206216_ok : checkTreeNode 11 72 13 [2,6,0,4,1,10,7,0,9,3] [] [] t206216 = true := by
  dsimp only [t206216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219473_ok,t219474_ok,t219475_ok]
  decide +kernel
def t181483 : CertTree := (.conflictDup 3 6 7 10)
theorem t181483_ok : checkTreeNode 11 72 12 [2,10,0,4,1,11,8,7,6,3] [] [] t181483 = true := by
  decide +kernel
def t181482 : CertTree := (.conflictDup 2 5 7 10)
theorem t181482_ok : checkTreeNode 11 72 12 [2,10,11,4,1,0,8,7,6,3] [] [] t181482 = true := by
  decide +kernel
def t181481 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181481_ok : checkTreeNode 11 72 12 [2,10,0,4,1,0,8,7,6,3] [11] [] t181481 = true := by
  decide +kernel
def t181480 : CertTree := (.branch false t206241 [(2,t206242),(5,t206243)])
theorem t181480_ok : checkTreeNode 11 72 12 [2,8,0,4,1,0,11,7,6,3] [] [] t181480 = true := by
  dsimp only [t181480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206241_ok,t206242_ok,t206243_ok]
  decide +kernel
def t181479 : CertTree := (.conflictDup 3 6 7 10)
theorem t181479_ok : checkTreeNode 11 72 12 [2,8,0,4,1,11,0,7,6,3] [] [] t181479 = true := by
  decide +kernel
def t181478 : CertTree := (.conflictDup 2 5 7 10)
theorem t181478_ok : checkTreeNode 11 72 12 [2,8,11,4,1,0,0,7,6,3] [] [] t181478 = true := by
  decide +kernel
def t181477 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t181477_ok : checkTreeNode 11 72 12 [2,8,0,4,1,0,0,7,6,3] [11] [] t181477 = true := by
  decide +kernel
def t181476 : CertTree := (.conflictDup 0 2 4 6)
theorem t181476_ok : checkTreeNode 11 72 12 [2,10,0,4,1,11,7,8,6,3] [] [] t181476 = true := by
  decide +kernel
def t181475 : CertTree := (.conflictDup 1 3 6 9)
theorem t181475_ok : checkTreeNode 11 72 12 [2,10,11,4,1,0,7,8,6,3] [] [] t181475 = true := by
  decide +kernel
def t181474 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181474_ok : checkTreeNode 11 72 12 [2,10,0,4,1,0,7,8,6,3] [11] [] t181474 = true := by
  decide +kernel
def t181473 : CertTree := (.branch false t206238 [(2,t206239),(5,t206240)])
theorem t181473_ok : checkTreeNode 11 72 12 [2,8,0,4,1,0,7,11,6,3] [] [] t181473 = true := by
  dsimp only [t181473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206238_ok,t206239_ok,t206240_ok]
  decide +kernel
def t181472 : CertTree := (.advance 4 6 t206237)
theorem t181472_ok : checkTreeNode 11 72 12 [2,8,0,4,1,11,7,0,6,3] [] [] t181472 = true := by
  dsimp only [t181472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206237_ok]
  decide +kernel
def t181471 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t181471_ok : checkTreeNode 11 72 12 [2,8,11,4,1,0,7,0,6,3] [] [] t181471 = true := by
  decide +kernel
def t181470 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181470_ok : checkTreeNode 11 72 12 [2,8,0,4,1,0,7,0,6,3] [11] [] t181470 = true := by
  decide +kernel
def t181469 : CertTree := (.branch false t206234 [(2,t206235),(5,t206236)])
theorem t181469_ok : checkTreeNode 11 72 12 [2,9,0,4,1,0,8,6,7,3] [] [] t181469 = true := by
  dsimp only [t181469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206234_ok,t206235_ok,t206236_ok]
  decide +kernel
def t181468 : CertTree := (.conflictDup 4 6 8 10)
theorem t181468_ok : checkTreeNode 11 72 12 [2,8,0,4,1,11,7,6,9,3] [] [] t181468 = true := by
  decide +kernel
def t181467 : CertTree := (.conflictDup 2 4 7 9)
theorem t181467_ok : checkTreeNode 11 72 12 [2,8,11,4,1,0,7,6,9,3] [] [] t181467 = true := by
  decide +kernel
def t181466 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181466_ok : checkTreeNode 11 72 12 [2,8,0,4,1,0,7,6,9,3] [11] [] t181466 = true := by
  decide +kernel
def t181465 : CertTree := (.branch false t206231 [(2,t206232),(5,t206233)])
theorem t181465_ok : checkTreeNode 11 72 12 [2,7,0,4,1,0,10,6,8,3] [] [] t181465 = true := by
  dsimp only [t181465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206231_ok,t206232_ok,t206233_ok]
  decide +kernel
def t181464 : CertTree := (.conflictDup 5 7 7 10)
theorem t181464_ok : checkTreeNode 11 72 12 [2,7,0,4,1,11,8,6,10,3] [] [] t181464 = true := by
  decide +kernel
def t181463 : CertTree := (.conflictDup 2 5 7 9)
theorem t181463_ok : checkTreeNode 11 72 12 [2,7,11,4,1,0,8,6,10,3] [] [] t181463 = true := by
  decide +kernel
def t181462 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181462_ok : checkTreeNode 11 72 12 [2,7,0,4,1,0,8,6,10,3] [11] [] t181462 = true := by
  decide +kernel
def t181461 : CertTree := (.branch false t206228 [(2,t206229),(5,t206230)])
theorem t181461_ok : checkTreeNode 11 72 12 [2,9,0,4,1,0,6,8,7,3] [] [] t181461 = true := by
  dsimp only [t181461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206228_ok,t206229_ok,t206230_ok]
  decide +kernel
def t181460 : CertTree := (.conflictDup 4 6 8 10)
theorem t181460_ok : checkTreeNode 11 72 12 [2,8,0,4,1,11,6,7,9,3] [] [] t181460 = true := by
  decide +kernel
def t181459 : CertTree := (.conflictDup 1 3 7 10)
theorem t181459_ok : checkTreeNode 11 72 12 [2,8,11,4,1,0,6,7,9,3] [] [] t181459 = true := by
  decide +kernel
def t181458 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181458_ok : checkTreeNode 11 72 12 [2,8,0,4,1,0,6,7,9,3] [11] [] t181458 = true := by
  decide +kernel
def t181457 : CertTree := (.branch false t206225 [(2,t206226),(5,t206227)])
theorem t181457_ok : checkTreeNode 11 72 12 [2,7,0,4,1,0,6,10,8,3] [] [] t181457 = true := by
  dsimp only [t181457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206225_ok,t206226_ok,t206227_ok]
  decide +kernel
def t181456 : CertTree := (.conflictDup 4 7 7 9)
theorem t181456_ok : checkTreeNode 11 72 12 [2,7,0,4,1,11,6,8,10,3] [] [] t181456 = true := by
  decide +kernel
def t181455 : CertTree := (.conflictDup 1 3 7 9)
theorem t181455_ok : checkTreeNode 11 72 12 [2,7,11,4,1,0,6,8,10,3] [] [] t181455 = true := by
  decide +kernel
def t181454 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181454_ok : checkTreeNode 11 72 12 [2,7,0,4,1,0,6,8,10,3] [11] [] t181454 = true := by
  decide +kernel
def t181453 : CertTree := (.branch false t206222 [(2,t206223),(5,t206224)])
theorem t181453_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,11,9,7,3] [] [] t181453 = true := by
  dsimp only [t181453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206222_ok,t206223_ok,t206224_ok]
  decide +kernel
def t181452 : CertTree := (.conflictDup 3 6 7 9)
theorem t181452_ok : checkTreeNode 11 72 12 [2,6,0,4,1,11,0,9,7,3] [] [] t181452 = true := by
  decide +kernel
def t181451 : CertTree := (.conflictDup 0 3 7 10)
theorem t181451_ok : checkTreeNode 11 72 12 [2,6,11,4,1,0,0,9,7,3] [] [] t181451 = true := by
  decide +kernel
def t181450 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t181450_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,0,9,7,3] [11] [] t181450 = true := by
  decide +kernel
def t181449 : CertTree := (.branch false t206219 [(2,t206220),(5,t206221)])
theorem t181449_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,9,11,7,3] [] [] t181449 = true := by
  dsimp only [t181449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206219_ok,t206220_ok,t206221_ok]
  decide +kernel
def t181448 : CertTree := (.advance 4 6 t206218)
theorem t181448_ok : checkTreeNode 11 72 12 [2,6,0,4,1,11,9,0,7,3] [] [] t181448 = true := by
  dsimp only [t181448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206218_ok]
  decide +kernel
def t181447 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181447_ok : checkTreeNode 11 72 12 [2,6,11,4,1,0,9,0,7,3] [] [] t181447 = true := by
  decide +kernel
def t181446 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181446_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,9,0,7,3] [11] [] t181446 = true := by
  decide +kernel
def t181445 : CertTree := (.conflictDup 4 6 8 10)
theorem t181445_ok : checkTreeNode 11 72 12 [2,6,0,4,1,11,10,7,9,3] [] [] t181445 = true := by
  decide +kernel
def t181444 : CertTree := (.conflictDup 0 3 7 10)
theorem t181444_ok : checkTreeNode 11 72 12 [2,6,11,4,1,0,10,7,9,3] [] [] t181444 = true := by
  decide +kernel
def t181443 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181443_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,10,7,9,3] [11] [] t181443 = true := by
  decide +kernel
def t181442 : CertTree := (.advance 8 10 t206217)
theorem t181442_ok : checkTreeNode 11 72 12 [2,6,0,4,1,10,0,7,9,3] [] [] t181442 = true := by
  dsimp only [t181442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206217_ok]
  decide +kernel
def t181441 : CertTree := (.conflictDup 5 7 7 10)
theorem t181441_ok : checkTreeNode 11 72 12 [2,6,0,4,1,11,9,7,10,3] [] [] t181441 = true := by
  decide +kernel
def t181440 : CertTree := (.conflictDup 1 3 7 9)
theorem t181440_ok : checkTreeNode 11 72 12 [2,6,11,4,1,0,9,7,10,3] [] [] t181440 = true := by
  decide +kernel
def t181439 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181439_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,9,7,10,3] [11] [] t181439 = true := by
  decide +kernel
def t181438 : CertTree := (.conflictDup 4 6 8 10)
theorem t181438_ok : checkTreeNode 11 72 12 [2,6,0,4,1,11,7,10,9,3] [] [] t181438 = true := by
  decide +kernel
def t181437 : CertTree := (.conflictDup 1 5 7 10)
theorem t181437_ok : checkTreeNode 11 72 12 [2,6,11,4,1,0,7,10,9,3] [] [] t181437 = true := by
  decide +kernel
def t181436 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181436_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,7,10,9,3] [11] [] t181436 = true := by
  decide +kernel
def t181435 : CertTree := (.advance 8 10 t206216)
theorem t181435_ok : checkTreeNode 11 72 12 [2,6,0,4,1,10,7,0,9,3] [] [] t181435 = true := by
  dsimp only [t181435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206216_ok]
  decide +kernel
def t181434 : CertTree := (.conflictDup 4 7 7 9)
theorem t181434_ok : checkTreeNode 11 72 12 [2,6,0,4,1,11,7,9,10,3] [] [] t181434 = true := by
  decide +kernel
def t181433 : CertTree := (.conflictDup 1 5 7 10)
theorem t181433_ok : checkTreeNode 11 72 12 [2,6,11,4,1,0,7,9,10,3] [] [] t181433 = true := by
  decide +kernel
def t181432 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t181432_ok : checkTreeNode 11 72 12 [2,6,0,4,1,0,7,9,10,3] [11] [] t181432 = true := by
  decide +kernel
def t148014 : CertTree := (.conflictDup 3 6 6 8)
theorem t148014_ok : checkTreeNode 11 72 11 [2,0,0,4,1,10,8,7,6,3] [] [] t148014 = true := by
  decide +kernel
def t148013 : CertTree := (.conflictDup 2 5 6 8)
theorem t148013_ok : checkTreeNode 11 72 11 [2,0,10,4,1,0,8,7,6,3] [] [] t148013 = true := by
  decide +kernel
def t148012 : CertTree := (.branch false t181481 [(2,t181482),(5,t181483)])
theorem t148012_ok : checkTreeNode 11 72 11 [2,10,0,4,1,0,8,7,6,3] [] [] t148012 = true := by
  dsimp only [t148012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181481_ok,t181482_ok,t181483_ok]
  decide +kernel
def t148011 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t148011_ok : checkTreeNode 11 72 11 [2,0,0,4,1,0,8,7,6,3] [10] [] t148011 = true := by
  decide +kernel
def t148010 : CertTree := (.branch false t181477 [(2,t181478),(5,t181479),(6,t181480)])
theorem t148010_ok : checkTreeNode 11 72 11 [2,8,0,4,1,0,0,7,6,3] [] [] t148010 = true := by
  dsimp only [t148010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181477_ok,t181478_ok,t181479_ok,t181480_ok]
  decide +kernel
def t148009 : CertTree := (.conflictDup 5 7 7 10)
theorem t148009_ok : checkTreeNode 11 72 11 [2,0,0,4,1,10,7,8,6,3] [] [] t148009 = true := by
  decide +kernel
def t148008 : CertTree := (.conflictDup 2 4 7 9)
theorem t148008_ok : checkTreeNode 11 72 11 [2,0,10,4,1,0,7,8,6,3] [] [] t148008 = true := by
  decide +kernel
def t148007 : CertTree := (.branch false t181474 [(2,t181475),(5,t181476)])
theorem t148007_ok : checkTreeNode 11 72 11 [2,10,0,4,1,0,7,8,6,3] [] [] t148007 = true := by
  dsimp only [t148007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181474_ok,t181475_ok,t181476_ok]
  decide +kernel
def t148006 : CertTree := (.dual 10001 [(333,p 0x89062863105922082),(1000,p 0x88e62863105922082),(334,p 0x44731438e1082)] [])
theorem t148006_ok : checkTreeNode 11 72 11 [2,0,0,4,1,0,7,8,6,3] [10] [] t148006 = true := by
  decide +kernel
def t148005 : CertTree := (.branch false t181470 [(2,t181471),(5,t181472),(7,t181473)])
theorem t148005_ok : checkTreeNode 11 72 11 [2,8,0,4,1,0,7,0,6,3] [] [] t148005 = true := by
  dsimp only [t148005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181470_ok,t181471_ok,t181472_ok,t181473_ok]
  decide +kernel
def t148004 : CertTree := (.advance 0 2 t181469)
theorem t148004_ok : checkTreeNode 11 72 11 [2,9,0,4,1,0,8,6,7,3] [] [] t148004 = true := by
  dsimp only [t148004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181469_ok]
  decide +kernel
def t148003 : CertTree := (.branch false t181466 [(2,t181467),(5,t181468)])
theorem t148003_ok : checkTreeNode 11 72 11 [2,8,0,4,1,0,7,6,9,3] [] [] t148003 = true := by
  dsimp only [t148003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181466_ok,t181467_ok,t181468_ok]
  decide +kernel
def t148002 : CertTree := (.advance 8 10 t181465)
theorem t148002_ok : checkTreeNode 11 72 11 [2,7,0,4,1,0,10,6,8,3] [] [] t148002 = true := by
  dsimp only [t148002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181465_ok]
  decide +kernel
def t148001 : CertTree := (.conflictDup 4 6 8 10)
theorem t148001_ok : checkTreeNode 11 72 11 [2,7,0,4,1,10,0,6,8,3] [] [] t148001 = true := by
  decide +kernel
def t148000 : CertTree := (.conflictDup 1 3 7 10)
theorem t148000_ok : checkTreeNode 11 72 11 [2,7,10,4,1,0,0,6,8,3] [] [] t148000 = true := by
  decide +kernel
def t147999 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t147999_ok : checkTreeNode 11 72 11 [2,7,0,4,1,0,0,6,8,3] [10] [] t147999 = true := by
  decide +kernel
def t147998 : CertTree := (.branch false t181462 [(2,t181463),(5,t181464)])
theorem t147998_ok : checkTreeNode 11 72 11 [2,7,0,4,1,0,8,6,10,3] [] [] t147998 = true := by
  dsimp only [t147998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181462_ok,t181463_ok,t181464_ok]
  decide +kernel
def t147997 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t147997_ok : checkTreeNode 11 72 11 [2,7,0,4,1,10,8,6,0,3] [] [] t147997 = true := by
  decide +kernel
def t147996 : CertTree := (.conflictDup 2 4 6 8)
theorem t147996_ok : checkTreeNode 11 72 11 [2,7,10,4,1,0,8,6,0,3] [] [] t147996 = true := by
  decide +kernel
def t147995 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147995_ok : checkTreeNode 11 72 11 [2,7,0,4,1,0,8,6,0,3] [10] [] t147995 = true := by
  decide +kernel
def t147994 : CertTree := (.advance 0 2 t181461)
theorem t147994_ok : checkTreeNode 11 72 11 [2,9,0,4,1,0,6,8,7,3] [] [] t147994 = true := by
  dsimp only [t147994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181461_ok]
  decide +kernel
def t147993 : CertTree := (.branch false t181458 [(2,t181459),(5,t181460)])
theorem t147993_ok : checkTreeNode 11 72 11 [2,8,0,4,1,0,6,7,9,3] [] [] t147993 = true := by
  dsimp only [t147993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181458_ok,t181459_ok,t181460_ok]
  decide +kernel
def t147992 : CertTree := (.advance 8 10 t181457)
theorem t147992_ok : checkTreeNode 11 72 11 [2,7,0,4,1,0,6,10,8,3] [] [] t147992 = true := by
  dsimp only [t147992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181457_ok]
  decide +kernel
def t147991 : CertTree := (.conflictDup 4 6 8 10)
theorem t147991_ok : checkTreeNode 11 72 11 [2,7,0,4,1,10,6,0,8,3] [] [] t147991 = true := by
  decide +kernel
def t147990 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147990_ok : checkTreeNode 11 72 11 [2,7,10,4,1,0,6,0,8,3] [] [] t147990 = true := by
  decide +kernel
def t147989 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147989_ok : checkTreeNode 11 72 11 [2,7,0,4,1,0,6,0,8,3] [10] [] t147989 = true := by
  decide +kernel
def t147988 : CertTree := (.branch false t181454 [(2,t181455),(5,t181456)])
theorem t147988_ok : checkTreeNode 11 72 11 [2,7,0,4,1,0,6,8,10,3] [] [] t147988 = true := by
  dsimp only [t147988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181454_ok,t181455_ok,t181456_ok]
  decide +kernel
def t147987 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t147987_ok : checkTreeNode 11 72 11 [2,7,0,4,1,10,6,8,0,3] [] [] t147987 = true := by
  decide +kernel
def t147986 : CertTree := (.conflictDup 2 4 6 8)
theorem t147986_ok : checkTreeNode 11 72 11 [2,7,10,4,1,0,6,8,0,3] [] [] t147986 = true := by
  decide +kernel
def t147985 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t147985_ok : checkTreeNode 11 72 11 [2,7,0,4,1,0,6,8,0,3] [10] [] t147985 = true := by
  decide +kernel
def t147984 : CertTree := (.branch false t181450 [(2,t181451),(5,t181452),(6,t181453)])
theorem t147984_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,0,9,7,3] [] [] t147984 = true := by
  dsimp only [t147984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181450_ok,t181451_ok,t181452_ok,t181453_ok]
  decide +kernel
def t147983 : CertTree := (.branch false t181446 [(2,t181447),(5,t181448),(7,t181449)])
theorem t147983_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,9,0,7,3] [] [] t147983 = true := by
  dsimp only [t147983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181446_ok,t181447_ok,t181448_ok,t181449_ok]
  decide +kernel
def t147982 : CertTree := (.branch false t181443 [(2,t181444),(5,t181445)])
theorem t147982_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,10,7,9,3] [] [] t147982 = true := by
  dsimp only [t147982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181443_ok,t181444_ok,t181445_ok]
  decide +kernel
def t147981 : CertTree := (.advance 4 6 t181442)
theorem t147981_ok : checkTreeNode 11 72 11 [2,6,0,4,1,10,0,7,9,3] [] [] t147981 = true := by
  dsimp only [t147981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181442_ok]
  decide +kernel
def t147980 : CertTree := (.conflictDup 1 3 7 9)
theorem t147980_ok : checkTreeNode 11 72 11 [2,6,10,4,1,0,0,7,9,3] [] [] t147980 = true := by
  decide +kernel
def t147979 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t147979_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,0,7,9,3] [10] [] t147979 = true := by
  decide +kernel
def t147978 : CertTree := (.branch false t181439 [(2,t181440),(5,t181441)])
theorem t147978_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,9,7,10,3] [] [] t147978 = true := by
  dsimp only [t147978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181439_ok,t181440_ok,t181441_ok]
  decide +kernel
def t147977 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t147977_ok : checkTreeNode 11 72 11 [2,6,0,4,1,10,9,7,0,3] [] [] t147977 = true := by
  decide +kernel
def t147976 : CertTree := (.conflictDup 1 3 6 8)
theorem t147976_ok : checkTreeNode 11 72 11 [2,6,10,4,1,0,9,7,0,3] [] [] t147976 = true := by
  decide +kernel
def t147975 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t147975_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,9,7,0,3] [10] [] t147975 = true := by
  decide +kernel
def t147974 : CertTree := (.branch false t181436 [(2,t181437),(5,t181438)])
theorem t147974_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,7,10,9,3] [] [] t147974 = true := by
  dsimp only [t147974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181436_ok,t181437_ok,t181438_ok]
  decide +kernel
def t147973 : CertTree := (.advance 4 6 t181435)
theorem t147973_ok : checkTreeNode 11 72 11 [2,6,0,4,1,10,7,0,9,3] [] [] t147973 = true := by
  dsimp only [t147973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181435_ok]
  decide +kernel
def t147972 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147972_ok : checkTreeNode 11 72 11 [2,6,10,4,1,0,7,0,9,3] [] [] t147972 = true := by
  decide +kernel
def t147971 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147971_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,7,0,9,3] [10] [] t147971 = true := by
  decide +kernel
def t147970 : CertTree := (.branch false t181432 [(2,t181433),(5,t181434)])
theorem t147970_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,7,9,10,3] [] [] t147970 = true := by
  dsimp only [t147970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181432_ok,t181433_ok,t181434_ok]
  decide +kernel
def t147969 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t147969_ok : checkTreeNode 11 72 11 [2,6,0,4,1,10,7,9,0,3] [] [] t147969 = true := by
  decide +kernel
def t147968 : CertTree := (.conflictDup 1 3 6 8)
theorem t147968_ok : checkTreeNode 11 72 11 [2,6,10,4,1,0,7,9,0,3] [] [] t147968 = true := by
  decide +kernel
def t147967 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t147967_ok : checkTreeNode 11 72 11 [2,6,0,4,1,0,7,9,0,3] [10] [] t147967 = true := by
  decide +kernel
def t108714 : CertTree := (.branch false t148011 [(1,t148012),(2,t148013),(5,t148014)])
theorem t108714_ok : checkTreeNode 11 72 10 [2,0,0,4,1,0,8,7,6,3] [] [] t108714 = true := by
  dsimp only [t108714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148011_ok,t148012_ok,t148013_ok,t148014_ok]
  decide +kernel
def t108713 : CertTree := (.advance 0 2 t148010)
theorem t108713_ok : checkTreeNode 11 72 10 [2,8,0,4,1,0,0,7,6,3] [] [] t108713 = true := by
  dsimp only [t108713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148010_ok]
  decide +kernel
def t108712 : CertTree := (.branch false t148006 [(1,t148007),(2,t148008),(5,t148009)])
theorem t108712_ok : checkTreeNode 11 72 10 [2,0,0,4,1,0,7,8,6,3] [] [] t108712 = true := by
  dsimp only [t108712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148006_ok,t148007_ok,t148008_ok,t148009_ok]
  decide +kernel
def t108711 : CertTree := (.advance 0 2 t148005)
theorem t108711_ok : checkTreeNode 11 72 10 [2,8,0,4,1,0,7,0,6,3] [] [] t108711 = true := by
  dsimp only [t108711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148005_ok]
  decide +kernel
def t108710 : CertTree := (.conflictDup 4 6 8 10)
theorem t108710_ok : checkTreeNode 11 72 10 [2,0,0,4,1,9,8,6,7,3] [] [] t108710 = true := by
  decide +kernel
def t108709 : CertTree := (.conflictDup 2 4 7 9)
theorem t108709_ok : checkTreeNode 11 72 10 [2,0,9,4,1,0,8,6,7,3] [] [] t108709 = true := by
  decide +kernel
def t108708 : CertTree := (.advance 8 10 t148004)
theorem t108708_ok : checkTreeNode 11 72 10 [2,9,0,4,1,0,8,6,7,3] [] [] t108708 = true := by
  dsimp only [t108708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148004_ok]
  decide +kernel
def t108707 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t108707_ok : checkTreeNode 11 72 10 [2,0,0,4,1,0,8,6,7,3] [9] [] t108707 = true := by
  decide +kernel
def t108706 : CertTree := (.conflictDup 4 7 7 10)
theorem t108706_ok : checkTreeNode 11 72 10 [2,0,0,4,1,9,7,6,8,3] [] [] t108706 = true := by
  decide +kernel
def t108705 : CertTree := (.conflictDup 2 5 7 9)
theorem t108705_ok : checkTreeNode 11 72 10 [2,0,9,4,1,0,7,6,8,3] [] [] t108705 = true := by
  decide +kernel
def t108704 : CertTree := (.conflictDup 0 2 8 10)
theorem t108704_ok : checkTreeNode 11 72 10 [2,9,0,4,1,0,7,6,8,3] [] [] t108704 = true := by
  decide +kernel
def t108703 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t108703_ok : checkTreeNode 11 72 10 [2,0,0,4,1,0,7,6,8,3] [9] [] t108703 = true := by
  decide +kernel
def t108702 : CertTree := (.advance 0 2 t148003)
theorem t108702_ok : checkTreeNode 11 72 10 [2,8,0,4,1,0,7,6,9,3] [] [] t108702 = true := by
  dsimp only [t108702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148003_ok]
  decide +kernel
def t108701 : CertTree := (.conflictDup 0 2 4 6)
theorem t108701_ok : checkTreeNode 11 72 10 [2,8,0,4,1,9,7,6,0,3] [] [] t108701 = true := by
  decide +kernel
def t108700 : CertTree := (.conflictDup 2 4 6 8)
theorem t108700_ok : checkTreeNode 11 72 10 [2,8,9,4,1,0,7,6,0,3] [] [] t108700 = true := by
  decide +kernel
def t108699 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t108699_ok : checkTreeNode 11 72 10 [2,8,0,4,1,0,7,6,0,3] [9] [] t108699 = true := by
  decide +kernel
def t108698 : CertTree := (.branch false t147999 [(2,t148000),(5,t148001),(6,t148002)])
theorem t108698_ok : checkTreeNode 11 72 10 [2,7,0,4,1,0,0,6,8,3] [] [] t108698 = true := by
  dsimp only [t108698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147999_ok,t148000_ok,t148001_ok,t148002_ok]
  decide +kernel
def t108697 : CertTree := (.branch false t147995 [(2,t147996),(5,t147997),(8,t147998)])
theorem t108697_ok : checkTreeNode 11 72 10 [2,7,0,4,1,0,8,6,0,3] [] [] t108697 = true := by
  dsimp only [t108697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147995_ok,t147996_ok,t147997_ok,t147998_ok]
  decide +kernel
def t108696 : CertTree := (.conflictDup 4 6 8 10)
theorem t108696_ok : checkTreeNode 11 72 10 [2,0,0,4,1,9,6,8,7,3] [] [] t108696 = true := by
  decide +kernel
def t108695 : CertTree := (.conflictDup 2 5 6 8)
theorem t108695_ok : checkTreeNode 11 72 10 [2,0,9,4,1,0,6,8,7,3] [] [] t108695 = true := by
  decide +kernel
def t108694 : CertTree := (.advance 8 10 t147994)
theorem t108694_ok : checkTreeNode 11 72 10 [2,9,0,4,1,0,6,8,7,3] [] [] t108694 = true := by
  dsimp only [t108694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147994_ok]
  decide +kernel
def t108693 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t108693_ok : checkTreeNode 11 72 10 [2,0,0,4,1,0,6,8,7,3] [9] [] t108693 = true := by
  decide +kernel
def t108692 : CertTree := (.conflictDup 5 7 7 9)
theorem t108692_ok : checkTreeNode 11 72 10 [2,0,0,4,1,9,6,7,8,3] [] [] t108692 = true := by
  decide +kernel
def t108691 : CertTree := (.conflictDup 2 4 6 8)
theorem t108691_ok : checkTreeNode 11 72 10 [2,0,9,4,1,0,6,7,8,3] [] [] t108691 = true := by
  decide +kernel
def t108690 : CertTree := (.conflictDup 0 2 8 10)
theorem t108690_ok : checkTreeNode 11 72 10 [2,9,0,4,1,0,6,7,8,3] [] [] t108690 = true := by
  decide +kernel
def t108689 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t108689_ok : checkTreeNode 11 72 10 [2,0,0,4,1,0,6,7,8,3] [9] [] t108689 = true := by
  decide +kernel
def t108688 : CertTree := (.advance 0 2 t147993)
theorem t108688_ok : checkTreeNode 11 72 10 [2,8,0,4,1,0,6,7,9,3] [] [] t108688 = true := by
  dsimp only [t108688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147993_ok]
  decide +kernel
def t108687 : CertTree := (.conflictDup 0 2 4 6)
theorem t108687_ok : checkTreeNode 11 72 10 [2,8,0,4,1,9,6,7,0,3] [] [] t108687 = true := by
  decide +kernel
def t108686 : CertTree := (.conflictDup 2 4 6 8)
theorem t108686_ok : checkTreeNode 11 72 10 [2,8,9,4,1,0,6,7,0,3] [] [] t108686 = true := by
  decide +kernel
def t108685 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t108685_ok : checkTreeNode 11 72 10 [2,8,0,4,1,0,6,7,0,3] [9] [] t108685 = true := by
  decide +kernel
def t108684 : CertTree := (.branch false t147989 [(2,t147990),(5,t147991),(7,t147992)])
theorem t108684_ok : checkTreeNode 11 72 10 [2,7,0,4,1,0,6,0,8,3] [] [] t108684 = true := by
  dsimp only [t108684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147989_ok,t147990_ok,t147991_ok,t147992_ok]
  decide +kernel
def t108683 : CertTree := (.branch false t147985 [(2,t147986),(5,t147987),(8,t147988)])
theorem t108683_ok : checkTreeNode 11 72 10 [2,7,0,4,1,0,6,8,0,3] [] [] t108683 = true := by
  dsimp only [t108683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147985_ok,t147986_ok,t147987_ok,t147988_ok]
  decide +kernel
def t108682 : CertTree := (.advance 8 10 t147984)
theorem t108682_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,0,9,7,3] [] [] t108682 = true := by
  dsimp only [t108682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147984_ok]
  decide +kernel
def t108681 : CertTree := (.advance 8 10 t147983)
theorem t108681_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,9,0,7,3] [] [] t108681 = true := by
  dsimp only [t108681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147983_ok]
  decide +kernel
def t108680 : CertTree := (.conflictDup 4 6 8 10)
theorem t108680_ok : checkTreeNode 11 72 10 [2,6,0,4,1,9,0,0,7,3] [] [] t108680 = true := by
  decide +kernel
def t108679 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108679_ok : checkTreeNode 11 72 10 [2,6,9,4,1,0,0,0,7,3] [] [] t108679 = true := by
  decide +kernel
def t108678 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t108678_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,0,0,7,3] [9] [] t108678 = true := by
  decide +kernel
def t108677 : CertTree := (.branch false t147979 [(2,t147980),(5,t147981),(6,t147982)])
theorem t108677_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,0,7,9,3] [] [] t108677 = true := by
  dsimp only [t108677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147979_ok,t147980_ok,t147981_ok,t147982_ok]
  decide +kernel
def t108676 : CertTree := (.branch false t147975 [(2,t147976),(5,t147977),(8,t147978)])
theorem t108676_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,9,7,0,3] [] [] t108676 = true := by
  dsimp only [t108676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147975_ok,t147976_ok,t147977_ok,t147978_ok]
  decide +kernel
def t108675 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t108675_ok : checkTreeNode 11 72 10 [2,6,0,4,1,9,0,7,0,3] [] [] t108675 = true := by
  decide +kernel
def t108674 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t108674_ok : checkTreeNode 11 72 10 [2,6,9,4,1,0,0,7,0,3] [] [] t108674 = true := by
  decide +kernel
def t108673 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t108673_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,0,7,0,3] [9] [] t108673 = true := by
  decide +kernel
def t108672 : CertTree := (.branch false t147971 [(2,t147972),(5,t147973),(7,t147974)])
theorem t108672_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,7,0,9,3] [] [] t108672 = true := by
  dsimp only [t108672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147971_ok,t147972_ok,t147973_ok,t147974_ok]
  decide +kernel
def t108671 : CertTree := (.branch false t147967 [(2,t147968),(5,t147969),(8,t147970)])
theorem t108671_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,7,9,0,3] [] [] t108671 = true := by
  dsimp only [t108671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147967_ok,t147968_ok,t147969_ok,t147970_ok]
  decide +kernel
def t108670 : CertTree := (.dual 11 [(1,p 0x5552907108308414420834618828c2),(2,p 0x264210)] [])
theorem t108670_ok : checkTreeNode 11 72 10 [2,6,0,4,1,9,7,0,0,3] [] [] t108670 = true := by
  decide +kernel
def t108669 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t108669_ok : checkTreeNode 11 72 10 [2,6,9,4,1,0,7,0,0,3] [] [] t108669 = true := by
  decide +kernel
def t108668 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t108668_ok : checkTreeNode 11 72 10 [2,6,0,4,1,0,7,0,0,3] [9] [] t108668 = true := by
  decide +kernel
def t69201 : CertTree := (.advance 8 10 t108714)
theorem t69201_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,8,7,6,3] [] [] t69201 = true := by
  dsimp only [t69201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108714_ok]
  decide +kernel
def t69200 : CertTree := (.conflictDup 4 6 8 10)
theorem t69200_ok : checkTreeNode 11 72 9 [2,0,0,4,1,8,0,7,6,3] [] [] t69200 = true := by
  decide +kernel
def t69199 : CertTree := (.conflictDup 2 5 7 9)
theorem t69199_ok : checkTreeNode 11 72 9 [2,0,8,4,1,0,0,7,6,3] [] [] t69199 = true := by
  decide +kernel
def t69198 : CertTree := (.advance 8 10 t108713)
theorem t69198_ok : checkTreeNode 11 72 9 [2,8,0,4,1,0,0,7,6,3] [] [] t69198 = true := by
  dsimp only [t69198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108713_ok]
  decide +kernel
def t69197 : CertTree := (.dual 10000 [(3333,p 0x2268c628631058a1082),(3334,p 0x739c1084)] [])
theorem t69197_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,0,7,6,3] [8] [] t69197 = true := by
  decide +kernel
def t69196 : CertTree := (.advance 8 10 t108712)
theorem t69196_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,7,8,6,3] [] [] t69196 = true := by
  dsimp only [t69196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108712_ok]
  decide +kernel
def t69195 : CertTree := (.conflictDup 4 6 8 10)
theorem t69195_ok : checkTreeNode 11 72 9 [2,0,0,4,1,8,7,0,6,3] [] [] t69195 = true := by
  decide +kernel
def t69194 : CertTree := (.dual 5000 [(104,p 0x2a520e4c931441881cc3162882),(521,p 0x2a520e3c7314398818c3162882),(729,p 0x4210)] [])
theorem t69194_ok : checkTreeNode 11 72 9 [2,0,8,4,1,0,7,0,6,3] [] [] t69194 = true := by
  decide +kernel
def t69193 : CertTree := (.advance 8 10 t108711)
theorem t69193_ok : checkTreeNode 11 72 9 [2,8,0,4,1,0,7,0,6,3] [] [] t69193 = true := by
  dsimp only [t69193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108711_ok]
  decide +kernel
def t69192 : CertTree := (.dual 10008 [(152,p 0x54a41ca94628a31079a2882),(909,p 0x54a41c88e62873106962082),(1363,p 0x84201084)] [])
theorem t69192_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,7,0,6,3] [8] [] t69192 = true := by
  decide +kernel
def t69191 : CertTree := (.branch false t108707 [(1,t108708),(2,t108709),(5,t108710)])
theorem t69191_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,8,6,7,3] [] [] t69191 = true := by
  dsimp only [t69191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108707_ok,t108708_ok,t108709_ok,t108710_ok]
  decide +kernel
def t69190 : CertTree := (.conflictDup 3 6 7 9)
theorem t69190_ok : checkTreeNode 11 72 9 [2,0,0,4,1,8,0,6,7,3] [] [] t69190 = true := by
  decide +kernel
def t69189 : CertTree := (.conflictDup 2 5 7 9)
theorem t69189_ok : checkTreeNode 11 72 9 [2,0,8,4,1,0,0,6,7,3] [] [] t69189 = true := by
  decide +kernel
def t69188 : CertTree := (.conflictDup 0 2 8 10)
theorem t69188_ok : checkTreeNode 11 72 9 [2,8,0,4,1,0,0,6,7,3] [] [] t69188 = true := by
  decide +kernel
def t69187 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t69187_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,0,6,7,3] [8] [] t69187 = true := by
  decide +kernel
def t69186 : CertTree := (.branch false t108703 [(1,t108704),(2,t108705),(5,t108706)])
theorem t69186_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,7,6,8,3] [] [] t69186 = true := by
  dsimp only [t69186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108703_ok,t108704_ok,t108705_ok,t108706_ok]
  decide +kernel
def t69185 : CertTree := (.conflictDup 3 6 6 8)
theorem t69185_ok : checkTreeNode 11 72 9 [2,0,0,4,1,8,7,6,0,3] [] [] t69185 = true := by
  decide +kernel
def t69184 : CertTree := (.conflictDup 2 5 6 8)
theorem t69184_ok : checkTreeNode 11 72 9 [2,0,8,4,1,0,7,6,0,3] [] [] t69184 = true := by
  decide +kernel
def t69183 : CertTree := (.branch false t108699 [(2,t108700),(5,t108701),(8,t108702)])
theorem t69183_ok : checkTreeNode 11 72 9 [2,8,0,4,1,0,7,6,0,3] [] [] t69183 = true := by
  dsimp only [t69183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108699_ok,t108700_ok,t108701_ok,t108702_ok]
  decide +kernel
def t69182 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t69182_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,7,6,0,3] [8] [] t69182 = true := by
  decide +kernel
def t69181 : CertTree := (.advance 0 2 t108698)
theorem t69181_ok : checkTreeNode 11 72 9 [2,7,0,4,1,0,0,6,8,3] [] [] t69181 = true := by
  dsimp only [t69181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108698_ok]
  decide +kernel
def t69180 : CertTree := (.advance 0 2 t108697)
theorem t69180_ok : checkTreeNode 11 72 9 [2,7,0,4,1,0,8,6,0,3] [] [] t69180 = true := by
  dsimp only [t69180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108697_ok]
  decide +kernel
def t69179 : CertTree := (.conflictDup 0 2 4 6)
theorem t69179_ok : checkTreeNode 11 72 9 [2,7,0,4,1,8,0,6,0,3] [] [] t69179 = true := by
  decide +kernel
def t69178 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t69178_ok : checkTreeNode 11 72 9 [2,7,8,4,1,0,0,6,0,3] [] [] t69178 = true := by
  decide +kernel
def t69177 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t69177_ok : checkTreeNode 11 72 9 [2,7,0,4,1,0,0,6,0,3] [8] [] t69177 = true := by
  decide +kernel
def t69176 : CertTree := (.branch false t108693 [(1,t108694),(2,t108695),(5,t108696)])
theorem t69176_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,6,8,7,3] [] [] t69176 = true := by
  dsimp only [t69176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108693_ok,t108694_ok,t108695_ok,t108696_ok]
  decide +kernel
def t69175 : CertTree := (.dual 137 [(7,p 0x2a520e290614828a41079a3082),(2,p 0x54841c69a2882),(8,p 0xa42058a1082)] [])
theorem t69175_ok : checkTreeNode 11 72 9 [2,0,0,4,1,8,6,0,7,3] [] [] t69175 = true := by
  decide +kernel
def t69174 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t69174_ok : checkTreeNode 11 72 9 [2,0,8,4,1,0,6,0,7,3] [] [] t69174 = true := by
  decide +kernel
def t69173 : CertTree := (.conflictDup 0 2 8 10)
theorem t69173_ok : checkTreeNode 11 72 9 [2,8,0,4,1,0,6,0,7,3] [] [] t69173 = true := by
  decide +kernel
def t69172 : CertTree := (.dual 10008 [(152,p 0x54a41ca94628a31079a2882),(909,p 0x54a41c88e62873106962082),(1363,p 0x84201084)] [])
theorem t69172_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,6,0,7,3] [8] [] t69172 = true := by
  decide +kernel
def t69171 : CertTree := (.branch false t108689 [(1,t108690),(2,t108691),(5,t108692)])
theorem t69171_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,6,7,8,3] [] [] t69171 = true := by
  dsimp only [t69171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108689_ok,t108690_ok,t108691_ok,t108692_ok]
  decide +kernel
def t69170 : CertTree := (.conflictDup 3 6 6 8)
theorem t69170_ok : checkTreeNode 11 72 9 [2,0,0,4,1,8,6,7,0,3] [] [] t69170 = true := by
  decide +kernel
def t69169 : CertTree := (.conflictDup 2 5 6 8)
theorem t69169_ok : checkTreeNode 11 72 9 [2,0,8,4,1,0,6,7,0,3] [] [] t69169 = true := by
  decide +kernel
def t69168 : CertTree := (.branch false t108685 [(2,t108686),(5,t108687),(8,t108688)])
theorem t69168_ok : checkTreeNode 11 72 9 [2,8,0,4,1,0,6,7,0,3] [] [] t69168 = true := by
  dsimp only [t69168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108685_ok,t108686_ok,t108687_ok,t108688_ok]
  decide +kernel
def t69167 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t69167_ok : checkTreeNode 11 72 9 [2,0,0,4,1,0,6,7,0,3] [8] [] t69167 = true := by
  decide +kernel
def t69166 : CertTree := (.advance 0 2 t108684)
theorem t69166_ok : checkTreeNode 11 72 9 [2,7,0,4,1,0,6,0,8,3] [] [] t69166 = true := by
  dsimp only [t69166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108684_ok]
  decide +kernel
def t69165 : CertTree := (.advance 0 2 t108683)
theorem t69165_ok : checkTreeNode 11 72 9 [2,7,0,4,1,0,6,8,0,3] [] [] t69165 = true := by
  dsimp only [t69165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108683_ok]
  decide +kernel
def t69164 : CertTree := (.conflictDup 0 2 4 6)
theorem t69164_ok : checkTreeNode 11 72 9 [2,7,0,4,1,8,6,0,0,3] [] [] t69164 = true := by
  decide +kernel
def t69163 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t69163_ok : checkTreeNode 11 72 9 [2,7,8,4,1,0,6,0,0,3] [] [] t69163 = true := by
  decide +kernel
def t69162 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t69162_ok : checkTreeNode 11 72 9 [2,7,0,4,1,0,6,0,0,3] [8] [] t69162 = true := by
  decide +kernel
def t69161 : CertTree := (.branch false t108678 [(2,t108679),(5,t108680),(6,t108681),(7,t108682)])
theorem t69161_ok : checkTreeNode 11 72 9 [2,6,0,4,1,0,0,0,7,3] [] [] t69161 = true := by
  dsimp only [t69161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108678_ok,t108679_ok,t108680_ok,t108681_ok,t108682_ok]
  decide +kernel
def t69160 : CertTree := (.branch false t108673 [(2,t108674),(5,t108675),(6,t108676),(8,t108677)])
theorem t69160_ok : checkTreeNode 11 72 9 [2,6,0,4,1,0,0,7,0,3] [] [] t69160 = true := by
  dsimp only [t69160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108673_ok,t108674_ok,t108675_ok,t108676_ok,t108677_ok]
  decide +kernel
def t69159 : CertTree := (.branch false t108668 [(2,t108669),(5,t108670),(7,t108671),(8,t108672)])
theorem t69159_ok : checkTreeNode 11 72 9 [2,6,0,4,1,0,7,0,0,3] [] [] t69159 = true := by
  dsimp only [t69159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108668_ok,t108669_ok,t108670_ok,t108671_ok,t108672_ok]
  decide +kernel
def t37474 : CertTree := (.branch false t69197 [(1,t69198),(2,t69199),(5,t69200),(6,t69201)])
theorem t37474_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,0,7,6,3] [] [] t37474 = true := by
  dsimp only [t37474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69197_ok,t69198_ok,t69199_ok,t69200_ok,t69201_ok]
  decide +kernel
def t37473 : CertTree := (.branch false t69192 [(1,t69193),(2,t69194),(5,t69195),(7,t69196)])
theorem t37473_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,7,0,6,3] [] [] t37473 = true := by
  dsimp only [t37473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69192_ok,t69193_ok,t69194_ok,t69195_ok,t69196_ok]
  decide +kernel
def t37472 : CertTree := (.dual 9999 [(357,p 0x55528e614728a39079a3082),(714,p 0x153c739848a1082),(1965,p 0x44739c48a1082),(535,p 0x111ce70a1082)] [])
theorem t37472_ok : checkTreeNode 11 72 8 [2,0,0,4,1,7,0,0,6,3] [] [] t37472 = true := by
  decide +kernel
def t37471 : CertTree := (.dual 10002 [(313,p 0x555548314398818c3162882),(937,p 0x5553c7314398818c3162882)] [])
theorem t37471_ok : checkTreeNode 11 72 8 [2,0,7,4,1,0,0,0,6,3] [] [] t37471 = true := by
  decide +kernel
def t37470 : CertTree := (.conflictDup 0 2 8 10)
theorem t37470_ok : checkTreeNode 11 72 8 [2,7,0,4,1,0,0,0,6,3] [] [] t37470 = true := by
  decide +kernel
def t37469 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t37469_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,0,0,6,3] [7] [] t37469 = true := by
  decide +kernel
def t37468 : CertTree := (.branch false t69187 [(1,t69188),(2,t69189),(5,t69190),(6,t69191)])
theorem t37468_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,0,6,7,3] [] [] t37468 = true := by
  dsimp only [t37468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69187_ok,t69188_ok,t69189_ok,t69190_ok,t69191_ok]
  decide +kernel
def t37467 : CertTree := (.branch false t69182 [(1,t69183),(2,t69184),(5,t69185),(8,t69186)])
theorem t37467_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,7,6,0,3] [] [] t37467 = true := by
  dsimp only [t37467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69182_ok,t69183_ok,t69184_ok,t69185_ok,t69186_ok]
  decide +kernel
def t37466 : CertTree := (.dual 10004 [(290,p 0xa94941528e614728a39079a3082),(435,p 0xa94941520e610728839069a2882),(724,p 0xa92940739c48a1082),(870,p 0x29290a1082)] [])
theorem t37466_ok : checkTreeNode 11 72 8 [2,0,0,4,1,7,0,6,0,3] [] [] t37466 = true := by
  decide +kernel
def t37465 : CertTree := (.dual 10000 [(833,p 0xa949415448314398818c3162882),(417,p 0xa9494153c7314318818c3162882)] [])
theorem t37465_ok : checkTreeNode 11 72 8 [2,0,7,4,1,0,0,6,0,3] [] [] t37465 = true := by
  decide +kernel
def t37464 : CertTree := (.branch false t69177 [(2,t69178),(5,t69179),(6,t69180),(8,t69181)])
theorem t37464_ok : checkTreeNode 11 72 8 [2,7,0,4,1,0,0,6,0,3] [] [] t37464 = true := by
  dsimp only [t37464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69177_ok,t69178_ok,t69179_ok,t69180_ok,t69181_ok]
  decide +kernel
def t37463 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t37463_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,0,6,0,3] [7] [] t37463 = true := by
  decide +kernel
def t37462 : CertTree := (.branch false t69172 [(1,t69173),(2,t69174),(5,t69175),(7,t69176)])
theorem t37462_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,6,0,7,3] [] [] t37462 = true := by
  dsimp only [t37462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69172_ok,t69173_ok,t69174_ok,t69175_ok,t69176_ok]
  decide +kernel
def t37461 : CertTree := (.branch false t69167 [(1,t69168),(2,t69169),(5,t69170),(8,t69171)])
theorem t37461_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,6,7,0,3] [] [] t37461 = true := by
  dsimp only [t37461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69167_ok,t69168_ok,t69169_ok,t69170_ok,t69171_ok]
  decide +kernel
def t37460 : CertTree := (.dual 10 [(1,p 0x55529071483084146962882),(1,p 0x29290a1082)] [])
theorem t37460_ok : checkTreeNode 11 72 8 [2,0,0,4,1,7,6,0,0,3] [] [] t37460 = true := by
  decide +kernel
def t37459 : CertTree := (.dual 5000 [(156,p 0xaaa520e548314398818c3162882),(469,p 0xaaa520e3c7314398818c3162882)] [])
theorem t37459_ok : checkTreeNode 11 72 8 [2,0,7,4,1,0,6,0,0,3] [] [] t37459 = true := by
  decide +kernel
def t37458 : CertTree := (.branch false t69162 [(2,t69163),(5,t69164),(7,t69165),(8,t69166)])
theorem t37458_ok : checkTreeNode 11 72 8 [2,7,0,4,1,0,6,0,0,3] [] [] t37458 = true := by
  dsimp only [t37458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69162_ok,t69163_ok,t69164_ok,t69165_ok,t69166_ok]
  decide +kernel
def t37457 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t37457_ok : checkTreeNode 11 72 8 [2,0,0,4,1,0,6,0,0,3] [7] [] t37457 = true := by
  decide +kernel
def t37456 : CertTree := (.advance 0 2 t69161)
theorem t37456_ok : checkTreeNode 11 72 8 [2,6,0,4,1,0,0,0,7,3] [] [] t37456 = true := by
  dsimp only [t37456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69161_ok]
  decide +kernel
def t37455 : CertTree := (.advance 0 2 t69160)
theorem t37455_ok : checkTreeNode 11 72 8 [2,6,0,4,1,0,0,7,0,3] [] [] t37455 = true := by
  dsimp only [t37455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69160_ok]
  decide +kernel
def t37454 : CertTree := (.advance 0 2 t69159)
theorem t37454_ok : checkTreeNode 11 72 8 [2,6,0,4,1,0,7,0,0,3] [] [] t37454 = true := by
  dsimp only [t37454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69159_ok]
  decide +kernel
def t37453 : CertTree := (.conflictDup 0 2 4 6)
theorem t37453_ok : checkTreeNode 11 72 8 [2,6,0,4,1,7,0,0,0,3] [] [] t37453 = true := by
  decide +kernel
def t37452 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t37452_ok : checkTreeNode 11 72 8 [2,6,7,4,1,0,0,0,0,3] [] [] t37452 = true := by
  decide +kernel
def t37451 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t37451_ok : checkTreeNode 11 72 8 [2,6,0,4,1,0,0,0,0,3] [7] [] t37451 = true := by
  decide +kernel
def t17562 : CertTree := (.branch false t37469 [(1,t37470),(2,t37471),(5,t37472),(6,t37473),(7,t37474)])
theorem t17562_ok : checkTreeNode 11 72 7 [2,0,0,4,1,0,0,0,6,3] [] [] t17562 = true := by
  dsimp only [t17562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37469_ok,t37470_ok,t37471_ok,t37472_ok,t37473_ok,t37474_ok]
  decide +kernel
def t17561 : CertTree := (.branch false t37463 [(1,t37464),(2,t37465),(5,t37466),(6,t37467),(8,t37468)])
theorem t17561_ok : checkTreeNode 11 72 7 [2,0,0,4,1,0,0,6,0,3] [] [] t17561 = true := by
  dsimp only [t17561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37463_ok,t37464_ok,t37465_ok,t37466_ok,t37467_ok,t37468_ok]
  decide +kernel
def t17560 : CertTree := (.branch false t37457 [(1,t37458),(2,t37459),(5,t37460),(7,t37461),(8,t37462)])
theorem t17560_ok : checkTreeNode 11 72 7 [2,0,0,4,1,0,6,0,0,3] [] [] t17560 = true := by
  dsimp only [t17560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37457_ok,t37458_ok,t37459_ok,t37460_ok,t37461_ok,t37462_ok]
  decide +kernel
def t17559 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t17559_ok : checkTreeNode 11 72 7 [2,0,0,4,1,6,0,0,0,3] [] [] t17559 = true := by
  decide +kernel
def t17558 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t17558_ok : checkTreeNode 11 72 7 [2,0,6,4,1,0,0,0,0,3] [] [] t17558 = true := by
  decide +kernel
def t17557 : CertTree := (.branch false t37451 [(2,t37452),(5,t37453),(6,t37454),(7,t37455),(8,t37456)])
theorem t17557_ok : checkTreeNode 11 72 7 [2,6,0,4,1,0,0,0,0,3] [] [] t17557 = true := by
  dsimp only [t17557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37451_ok,t37452_ok,t37453_ok,t37454_ok,t37455_ok,t37456_ok]
  decide +kernel
def t17556 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t17556_ok : checkTreeNode 11 72 7 [2,0,0,4,1,0,0,0,0,3] [6] [] t17556 = true := by
  decide +kernel
def t6231 : CertTree := (.branch false t17556 [(1,t17557),(2,t17558),(5,t17559),(6,t17560),(7,t17561),(8,t17562)])
theorem t6231_ok : checkTreeNode 11 72 6 [2,0,0,4,1,0,0,0,0,3] [] [] t6231 = true := by
  dsimp only [t6231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17556_ok,t17557_ok,t17558_ok,t17559_ok,t17560_ok,t17561_ok,t17562_ok]
  decide +kernel
def t1728 : CertTree := (.advance 3 5 t6231)
theorem t1728_ok : checkTreeNode 11 72 5 [2,0,0,4,1,0,0,0,0,3] [] [] t1728 = true := by
  dsimp only [t1728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6231_ok]
  decide +kernel
end Pure11L72
